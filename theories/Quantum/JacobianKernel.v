(* theories/Quantum/JacobianKernel.v *)

(** Quantum-circuit Jacobian kernel.

    A parametrized circuit gives an expectation value [f theta x].  Its
    Jacobian features are obtained from the parameter-shift rule, the standard
    hardware-compatible gradient formula, and the quantum NTK is their
    inner product:

      QNTK(x,y) = sum_k J_k(x) J_k(y),   J_k(x) = (f(theta+pi/2 e_k) x
                                                   - f(theta-pi/2 e_k) x) / 2.

    This mirrors the classical NTK construction (kernel from model
    derivatives) and reuses the shared Gram layer of [Kernel/Core.v].  Here
    [f] is any expectation function; [Circuit.v] constructs [f] from gates,
    states and observables and proves the shift rule is its exact derivative.  The
    scalar surrogates of the first section are related to it by the
    bridge theorems at the end of this file. *)

From Stdlib Require Import Reals Arith Lra Psatz Lia Ring FunctionalExtensionality.
From KernelCert.Kernel Require Import Core Jacobian.
From KernelCert.Quantum Require Import Superposition.

Module QuantumJacobianKernel.

Local Open Scope R_scope.

Import GramKernel.

(** ** Scalar QNTK surrogates

    Assumption-explicit noise, size-scaling and gain estimates.  The Jacobian
    kernel below is related to them by bridge theorems. *)

(* Noise-aware estimate: multiplicative first-order attenuation model. *)
Definition fault_tolerant_qntk_estimate (ideal_kernel error_rate : R) : R :=
  ideal_kernel * (1 - error_rate).

Lemma fault_tolerance_bound :
  forall (ideal_kernel error_rate : R),
    0 <= ideal_kernel ->
    0 <= error_rate <= 1 ->
    0 <= fault_tolerant_qntk_estimate ideal_kernel error_rate <= ideal_kernel.
Proof.
  intros ideal_kernel error_rate hideal [hnoise0 hnoise1].
  unfold fault_tolerant_qntk_estimate.
  split.
  - apply Rmult_le_pos; lra.
  - eapply Rle_trans with (r2 := ideal_kernel * 1).
    + apply Rmult_le_compat_l; lra.
    + right. ring.
Qed.

(* Linear-in-system-size surrogate used in many QNTK scaling discussions. *)
Definition scalable_qntk_estimate (system_size : nat) (per_qubit_kernel : R) : R :=
  INR system_size * per_qubit_kernel.

Lemma scalability_is_nonnegative :
  forall (system_size : nat) (per_qubit_kernel : R),
    0 <= per_qubit_kernel ->
    0 <= scalable_qntk_estimate system_size per_qubit_kernel.
Proof.
  intros system_size per_qubit_kernel hbase.
  unfold scalable_qntk_estimate.
  apply Rmult_le_pos; [apply pos_INR | exact hbase].
Qed.

Lemma scalability_grows_linearly :
  forall (n m : nat) (per_qubit_kernel : R),
    (n <= m)%nat ->
    0 <= per_qubit_kernel ->
    scalable_qntk_estimate n per_qubit_kernel <=
    scalable_qntk_estimate m per_qubit_kernel.
Proof.
  intros n m per_qubit_kernel hnm hbase.
  unfold scalable_qntk_estimate.
  apply Rmult_le_compat_r.
  - exact hbase.
  - apply le_INR. exact hnm.
Qed.

Lemma scalability_increment :
  forall (n : nat) (per_qubit_kernel : R),
    scalable_qntk_estimate (S n) per_qubit_kernel =
    scalable_qntk_estimate n per_qubit_kernel + per_qubit_kernel.
Proof.
  intros n per_qubit_kernel.
  unfold scalable_qntk_estimate.
  rewrite S_INR.
  lra.
Qed.

(* Aggregate error envelope under independent per-component error surrogates. *)
Definition aggregate_error_bound (system_size : nat) (error_rate : R) : R :=
  INR system_size * error_rate.

Lemma error_accumulation_bound_nonnegative :
  forall (system_size : nat) (error_rate : R),
    0 <= error_rate ->
    0 <= aggregate_error_bound system_size error_rate.
Proof.
  intros system_size error_rate herr.
  unfold aggregate_error_bound.
  apply Rmult_le_pos; [apply pos_INR | exact herr].
Qed.

(* Compositional gains are explicit, assumption-driven inputs. *)

Definition effective_qntk_estimate
  (system_size : nat)
  (base_kernel superposition_gain entanglement_gain error_rate : R) : R :=
  fault_tolerant_qntk_estimate
    (scalable_qntk_estimate system_size
      (base_kernel + superposition_gain + entanglement_gain))
    error_rate.

Lemma effective_qntk_nonnegative :
  forall
    (system_size : nat)
    (base_kernel superposition_gain entanglement_gain error_rate : R),
    0 <= base_kernel ->
    0 <= superposition_gain ->
    0 <= entanglement_gain ->
    0 <= error_rate <= 1 ->
    0 <= effective_qntk_estimate
      system_size base_kernel superposition_gain entanglement_gain error_rate.
Proof.
  intros system_size base_kernel superposition_gain entanglement_gain error_rate.
  intros hbase hsup hent hnoise.
  unfold effective_qntk_estimate.
  pose proof (fault_tolerance_bound
    (scalable_qntk_estimate system_size
      (base_kernel + superposition_gain + entanglement_gain))
    error_rate) as hbound.
  assert (0 <= scalable_qntk_estimate system_size
      (base_kernel + superposition_gain + entanglement_gain)) as hscaled.
  { apply scalability_is_nonnegative. lra. }
  specialize (hbound hscaled hnoise).
  exact (proj1 hbound).
Qed.

(** ** Abstract parametrized circuits and the parameter-shift Jacobian *)

Definition params := Jacobian.params.

Definition shift (theta : params) (k : nat) (delta : R) : params :=
  fun j => if Nat.eqb j k then theta j + delta else theta j.

(** [f theta x] is the circuit's expectation value on input [x]. *)
Definition param_shift_jacobian {X : Type}
    (f : params -> X -> R) (theta : params) (k : nat) (x : X) : R :=
  (f (shift theta k (PI / 2)) x - f (shift theta k (- (PI / 2))) x) / 2.

(** The quantum NTK is the shared Jacobian kernel of the shift features. *)
Definition qntk {X : Type} (f : params -> X -> R) (theta : params)
    (nparams : nat) (x y : X) : R :=
  Jacobian.jacobian_kernel (param_shift_jacobian f theta) nparams x y.

Theorem qntk_symmetric :
  forall (X : Type) (f : params -> X -> R) theta nparams x y,
    qntk f theta nparams x y = qntk f theta nparams y x.
Proof.
  intros. apply Jacobian.jacobian_kernel_symmetric.
Qed.

Theorem qntk_psd :
  forall (X : Type) (f : params -> X -> R) theta nparams,
    GramKernel.psd (qntk f theta nparams).
Proof.
  intros. apply Jacobian.jacobian_kernel_psd.
Qed.

Theorem qntk_diagonal_nonnegative :
  forall (X : Type) (f : params -> X -> R) theta nparams x,
    0 <= qntk f theta nparams x x.
Proof.
  intros. apply Jacobian.jacobian_kernel_diagonal_nonnegative.
Qed.

(** ** Noise: attenuating the expectation value *)

Definition noisy {X : Type} (eps : R) (f : params -> X -> R) : params -> X -> R :=
  fun theta x => (1 - eps) * f theta x.

Theorem noisy_jacobian :
  forall (X : Type) eps (f : params -> X -> R) theta k x,
    param_shift_jacobian (noisy eps f) theta k x =
    (1 - eps) * param_shift_jacobian f theta k x.
Proof.
  intros. unfold param_shift_jacobian, noisy. cbv beta. field.
Qed.

Theorem noisy_qntk_scaling :
  forall (X : Type) eps (f : params -> X -> R) theta nparams x y,
    qntk (noisy eps f) theta nparams x y =
    (1 - eps) * (1 - eps) * qntk f theta nparams x y.
Proof.
  intros X eps f theta nparams x y.
  unfold qntk.
  assert (H : param_shift_jacobian (noisy eps f) theta =
              fun k z => (1 - eps) * param_shift_jacobian f theta k z).
  { apply functional_extensionality; intro k.
    apply functional_extensionality; intro z.
    apply noisy_jacobian. }
  rewrite H. apply Jacobian.jacobian_kernel_scale.
Qed.

(** Jacobian-level noise is no larger than the scalar fault-tolerance
    surrogate on the diagonal. *)
Theorem noisy_qntk_below_fault_tolerant_estimate :
  forall (X : Type) eps (f : params -> X -> R) theta nparams x,
    0 <= eps <= 1 ->
    0 <= qntk (noisy eps f) theta nparams x x <=
    fault_tolerant_qntk_estimate
      (qntk f theta nparams x x) eps.
Proof.
  intros X eps f theta nparams x [He0 He1].
  rewrite noisy_qntk_scaling.
  unfold fault_tolerant_qntk_estimate.
  pose proof (qntk_diagonal_nonnegative X f theta nparams x) as H.
  assert (H1 : 0 <= (1 - eps) * qntk f theta nparams x x)
    by (apply Rmult_le_pos; lra).
  assert (H2 : 0 <= (1 - eps) * qntk f theta nparams x x * eps)
    by (apply Rmult_le_pos; lra).
  split; nra.
Qed.

(** ** Concrete circuit: RY rotations on real-amplitude qubit states *)

Definition QuantumState := Superposition.QuantumState.

Definition basis0 : QuantumState := fun i => if Nat.eqb i 0 then 1 else 0.

(** RY(a) acts on the amplitudes at indices 0 and 1 and fixes the rest. *)
Definition ry (a : R) (psi : QuantumState) : QuantumState :=
  fun i =>
    match i with
    | O => cos (a / 2) * psi 0%nat - sin (a / 2) * psi 1%nat
    | S O => sin (a / 2) * psi 0%nat + cos (a / 2) * psi 1%nat
    | _ => psi i
    end.

Definition expect_Z (psi : QuantumState) : R :=
  psi 0%nat * psi 0%nat - psi 1%nat * psi 1%nat.

(** Gates act linearly on superpositions. *)
Theorem ry_preserves_superposition :
  forall a b1 b2 alpha beta i,
    ry a (Superposition.superposition b1 b2 alpha beta) i =
    Superposition.superposition (ry a b1) (ry a b2) alpha beta i.
Proof.
  intros a b1 b2 alpha beta [| [| i]];
    unfold Superposition.superposition, Superposition.Vadd,
      Superposition.Vscale, ry; ring.
Qed.

(** Encode [x] with RY(x), apply the trainable RY(theta), measure Z. *)
Definition qubit_circuit (theta x : R) : R :=
  expect_Z (ry theta (ry x basis0)).

Theorem qubit_circuit_closed_form :
  forall theta x, qubit_circuit theta x = cos (theta + x).
Proof.
  intros theta x.
  unfold qubit_circuit, expect_Z, ry, basis0. simpl.
  assert (Hh : (theta + x) = 2 * (theta / 2 + x / 2)) by lra.
  rewrite Hh, cos_2a, cos_plus, sin_plus.
  ring.
Qed.

(** An [n]-qubit product circuit, one trainable angle per qubit, measuring
    the sum of single-qubit Z observables (expectations add on product states). *)
Fixpoint product_circuit (n : nat) (theta : params) (x : R) : R :=
  match n with
  | O => 0
  | S k => product_circuit k theta x + qubit_circuit (theta k) x
  end.

Lemma product_circuit_shift :
  forall n theta k delta x,
    product_circuit n (shift theta k delta) x =
    product_circuit n theta x +
    (if Nat.ltb k n then cos (theta k + delta + x) - cos (theta k + x) else 0).
Proof.
  intros n theta k delta x.
  induction n as [| m IH].
  - simpl. destruct k; simpl; ring.
  - simpl product_circuit. rewrite IH.
    unfold shift.
    destruct (Nat.eqb m k) eqn:Hmk.
    + apply Nat.eqb_eq in Hmk. subst m.
      replace (Nat.ltb k k) with false by (symmetry; apply Nat.ltb_irrefl).
      replace (Nat.ltb k (S k)) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite !qubit_circuit_closed_form. ring.
    + apply Nat.eqb_neq in Hmk.
      replace (Nat.ltb k (S m)) with (Nat.ltb k m).
      * rewrite !qubit_circuit_closed_form. ring.
      * destruct (Nat.ltb k m) eqn:H1, (Nat.ltb k (S m)) eqn:H2; try reflexivity.
        -- apply Nat.ltb_lt in H1. apply Nat.ltb_ge in H2. lia.
        -- apply Nat.ltb_ge in H1. apply Nat.ltb_lt in H2. lia.
Qed.

Lemma cos_shift_up : forall a, cos (a + PI / 2) = - sin a.
Proof.
  intro a. rewrite cos_plus, cos_PI2, sin_PI2. ring.
Qed.

Lemma cos_shift_down : forall a, cos (a + - (PI / 2)) = sin a.
Proof.
  intro a. rewrite cos_plus, cos_neg, sin_neg, cos_PI2, sin_PI2. ring.
Qed.

Theorem product_circuit_jacobian :
  forall n theta k x,
    param_shift_jacobian (product_circuit n) theta k x =
    if Nat.ltb k n then - sin (theta k + x) else 0.
Proof.
  intros n theta k x.
  unfold param_shift_jacobian.
  rewrite !product_circuit_shift.
  destruct (Nat.ltb k n); [| lra].
  replace (theta k + PI / 2 + x) with ((theta k + x) + PI / 2) by ring.
  replace (theta k + - (PI / 2) + x) with ((theta k + x) + - (PI / 2)) by ring.
  rewrite cos_shift_up, cos_shift_down. lra.
Qed.

(** The shift rule agrees with the analytic derivative for the qubit gate. *)
Theorem qubit_circuit_shift_is_derivative :
  forall theta x,
    derivable_pt_lim (fun t => qubit_circuit t x) theta
      (param_shift_jacobian (fun th (y : R) => qubit_circuit (th 0%nat) y)
        (fun _ => theta) 0%nat x).
Proof.
  intros theta x.
  unfold param_shift_jacobian, shift. simpl.
  rewrite !qubit_circuit_closed_form.
  replace (theta + PI / 2 + x) with ((theta + x) + PI / 2) by ring.
  replace (theta + - (PI / 2) + x) with ((theta + x) + - (PI / 2)) by ring.
  rewrite cos_shift_up, cos_shift_down.
  replace ((- sin (theta + x) - sin (theta + x)) / 2) with (- sin (theta + x)) by lra.
  assert (Hf : (fun t => qubit_circuit t x) = (fun t => cos (t + x))).
  { apply functional_extensionality; intro t. apply qubit_circuit_closed_form. }
  rewrite Hf.
  assert (H1 : derivable_pt_lim (fun t => t + x) theta 1).
  { replace 1 with (1 + 0) by ring.
    apply derivable_pt_lim_plus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const]. }
  pose proof (derivable_pt_lim_comp (fun t => t + x) cos theta 1 (- sin (theta + x))
    H1 (derivable_pt_lim_cos (theta + x))) as H.
  rewrite Rmult_1_r in H.
  exact H.
Qed.

(** ** Closed-form QNTK of the product circuit and the scaling bridge *)

Fixpoint sin_gram (theta : params) (nparams : nat) (x y : R) : R :=
  match nparams with
  | O => 0
  | S k => sin_gram theta k x y + sin (theta k + x) * sin (theta k + y)
  end.

Theorem product_circuit_qntk_closed_form :
  forall n theta nparams x y,
    (nparams <= n)%nat ->
    qntk (product_circuit n) theta nparams x y = sin_gram theta nparams x y.
Proof.
  intros n theta nparams x y.
  induction nparams as [| k IH]; intro Hle; [reflexivity |].
  unfold qntk in *. cbn [Jacobian.jacobian_kernel sin_gram].
  rewrite IH by lia.
  rewrite !product_circuit_jacobian.
  replace (Nat.ltb k n) with true by (symmetry; apply Nat.ltb_lt; lia).
  ring.
Qed.

(** With every angle equal, the Jacobian kernel is exactly the linear
    per-qubit scaling surrogate [n * q]. *)
Theorem uniform_product_qntk_is_scalable_estimate :
  forall n theta0 x y,
    qntk (product_circuit n) (fun _ => theta0) n x y =
    scalable_qntk_estimate n
      (sin (theta0 + x) * sin (theta0 + y)).
Proof.
  intros n theta0 x y.
  rewrite product_circuit_qntk_closed_form by lia.
  unfold scalable_qntk_estimate.
  induction n as [| k IH]; [simpl; ring |].
  simpl sin_gram. rewrite IH, S_INR. ring.
Qed.

(** ** Large-system limit

    Dividing by the number of qubits gives a normalized kernel; for the
    uniform product circuit it is constant for [n >= 1], so it converges as
    the system grows to the per-qubit kernel. *)
Theorem uniform_product_qntk_large_system_limit :
  forall theta0,
    InfiniteLimit.kernel_converges
      (fun n x y =>
        qntk (product_circuit n) (fun _ => theta0) n x y / INR n)
      (fun x y => sin (theta0 + x) * sin (theta0 + y)).
Proof.
  intros theta0.
  apply InfiniteLimit.eventually_constant_converges.
  intros x y. exists 1%nat. intros n Hn.
  rewrite uniform_product_qntk_is_scalable_estimate.
  unfold scalable_qntk_estimate.
  assert (INR n <> 0) by (apply not_0_INR; lia).
  field. assumption.
Qed.

End QuantumJacobianKernel.
