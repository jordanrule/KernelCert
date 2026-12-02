(* theories/Quantum/Circuit.v *)

(** Parametrized quantum circuits and an exact parameter-shift rule.

    States live in a finite-dimensional real inner-product space (the real
    form of a complex Hilbert space: [C^d] is [R^{2d}], Hermitian observables
    are symmetric operators, and [exp(-i t G / 2)] with [G^2 = I] is the
    rotation [cos(t/2) I + sin(t/2) J] with [J = -iG] skew and orthogonal).

    A circuit is a list of gates, each either a fixed isometry or a rotation
    [exp(t J / 2)] by a trainable parameter, followed by the measurement of an
    observable on an encoded input state.  Every parameter drives at most one
    gate.  We prove that the expectation value has the form
    [A + B cos t + C sin t] in each parameter and that the parameter-shift
    quantity of [JacobianKernel.v] is its exact derivative, so the quantum
    kernel there is the Jacobian kernel of a circuit, not of an assumed [f]. *)

From Stdlib Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
Import ListNotations.
From KernelCert.Kernel Require Import Core Jacobian.
From KernelCert.Quantum Require Import JacobianKernel.

Module QuantumCircuit.

Local Open Scope R_scope.

Definition V := nat -> R.

Definition vadd (u v : V) : V := fun i => u i + v i.
Definition vsc (c : R) (u : V) : V := fun i => c * u i.

Fixpoint ip (n : nat) (u v : V) : R :=
  match n with
  | O => 0
  | S m => ip m u v + u m * v m
  end.

Lemma ip_sym : forall n u v, ip n u v = ip n v u.
Proof.
  induction n as [| m IH]; intros u v; [reflexivity |].
  cbn [ip]. rewrite IH. ring.
Qed.

Lemma ip_add_l : forall n u v w, ip n (vadd u v) w = ip n u w + ip n v w.
Proof.
  induction n as [| m IH]; intros u v w; cbn [ip]; [ring |].
  rewrite IH. unfold vadd. ring.
Qed.

Lemma ip_sc_l : forall n c u v, ip n (vsc c u) v = c * ip n u v.
Proof.
  induction n as [| m IH]; intros c u v; cbn [ip]; [ring |].
  rewrite IH. unfold vsc. ring.
Qed.

Lemma ip_add_r : forall n u v w, ip n u (vadd v w) = ip n u v + ip n u w.
Proof.
  intros. rewrite ip_sym, ip_add_l, (ip_sym n v u), (ip_sym n w u). ring.
Qed.

Lemma ip_sc_r : forall n c u v, ip n u (vsc c v) = c * ip n u v.
Proof.
  intros. rewrite ip_sym, ip_sc_l, ip_sym. reflexivity.
Qed.

Definition Lin2 (L : V -> V) : Prop :=
  forall c d a b,
    L (vadd (vsc c a) (vsc d b)) = vadd (vsc c (L a)) (vsc d (L b)).

Lemma lin2_comp :
  forall L1 L2, Lin2 L1 -> Lin2 L2 -> Lin2 (fun v => L2 (L1 v)).
Proof.
  intros L1 L2 H1 H2 c d a b.
  rewrite H1. apply H2.
Qed.

Section Model.

Variable n : nat.

(** A generator [J]: linear, skew-adjoint and orthogonal. *)
Record Generator := {
  gen : V -> V;
  gen_lin : Lin2 gen;
  gen_skew : forall u v, ip n (gen u) v = - ip n u (gen v);
  gen_orth : forall u v, ip n (gen u) (gen v) = ip n u v
}.

(** A fixed gate: a linear inner-product-preserving map. *)
Record FixedGate := {
  fx : V -> V;
  fx_lin : Lin2 fx;
  fx_iso : forall u v, ip n (fx u) (fx v) = ip n u v
}.

(** A measured observable: a linear self-adjoint map. *)
Record Observable := {
  ob : V -> V;
  ob_lin : Lin2 ob;
  ob_sa : forall u v, ip n (ob u) v = ip n u (ob v)
}.

Definition rot (G : Generator) (t : R) (v : V) : V :=
  vadd (vsc (cos (t / 2)) v) (vsc (sin (t / 2)) (gen G v)).

Lemma rot_lin2 : forall G t, Lin2 (rot G t).
Proof.
  intros G t c d a b. unfold rot.
  rewrite (gen_lin G).
  apply functional_extensionality; intro i. unfold vadd, vsc. ring.
Qed.

(** Parametrized rotations are unitary (inner-product preserving). *)
Theorem rot_preserves_ip :
  forall G t u v, ip n (rot G t u) (rot G t v) = ip n u v.
Proof.
  intros G t u v. unfold rot.
  rewrite !ip_add_l, !ip_add_r, !ip_sc_l, !ip_sc_r.
  rewrite (gen_skew G u v), (gen_orth G u v).
  pose proof (sin2_cos2 (t / 2)) as H.
  unfold Rsqr in H.
  assert (Hz : ip n u v * (sin (t / 2) * sin (t / 2) + cos (t / 2) * cos (t / 2))
               = ip n u v) by (rewrite H; ring).
  nra.
Qed.

Inductive gate :=
  | Fix (F : FixedGate)
  | Par (k : nat) (G : Generator).

Definition gate_apply (theta : nat -> R) (g : gate) (v : V) : V :=
  match g with
  | Fix F => fx F v
  | Par k G => rot G (theta k) v
  end.

Fixpoint run (theta : nat -> R) (gs : list gate) : V -> V :=
  match gs with
  | [] => fun v => v
  | g :: r => fun v => run theta r (gate_apply theta g v)
  end.

Fixpoint gparams (gs : list gate) : list nat :=
  match gs with
  | [] => []
  | Fix _ :: r => gparams r
  | Par k _ :: r => k :: gparams r
  end.

Lemma gate_lin2 : forall theta g, Lin2 (gate_apply theta g).
Proof.
  intros theta [F | k G]; simpl; [apply (fx_lin F) | apply rot_lin2].
Qed.

Lemma run_lin2 : forall theta gs, Lin2 (run theta gs).
Proof.
  intros theta gs.
  induction gs as [| g r IH]; simpl.
  - intros c d a b. reflexivity.
  - apply (lin2_comp (gate_apply theta g) (run theta r)); [apply gate_lin2 | exact IH].
Qed.

Lemma run_app :
  forall theta a b v, run theta (a ++ b) v = run theta b (run theta a v).
Proof.
  intros theta a. induction a as [| g r IH]; intros b v; simpl; [reflexivity | apply IH].
Qed.

Lemma gparams_app :
  forall a b, gparams (a ++ b) = gparams a ++ gparams b.
Proof.
  induction a as [| [F | k G] r IH]; intros b; simpl; [reflexivity | apply IH | rewrite IH; reflexivity].
Qed.

Lemma run_irrel :
  forall gs theta1 theta2,
    (forall j, In j (gparams gs) -> theta1 j = theta2 j) ->
    forall v, run theta1 gs v = run theta2 gs v.
Proof.
  induction gs as [| [F | k G] r IH]; intros t1 t2 H v; simpl.
  - reflexivity.
  - apply IH. intros j Hj. apply H. exact Hj.
  - rewrite (H k (or_introl eq_refl)).
    apply IH. intros j Hj. apply H. right. exact Hj.
Qed.

Lemma split_param :
  forall gs k,
    In k (gparams gs) ->
    exists pre G post, gs = pre ++ Par k G :: post.
Proof.
  induction gs as [| [F | j G] r IH]; intros k Hin; simpl in Hin.
  - destruct Hin.
  - destruct (IH k Hin) as [pre [G [post E]]].
    exists (Fix F :: pre), G, post. simpl. rewrite E. reflexivity.
  - destruct Hin as [H | H].
    + subst j. exists [], G, r. reflexivity.
    + destruct (IH k H) as [pre [G' [post E]]].
      exists (Par j G :: pre), G', post. simpl. rewrite E. reflexivity.
Qed.

Definition setp := Jacobian.setp.

Lemma shift_is_setp :
  forall theta k delta,
    QuantumJacobianKernel.shift theta k delta = setp theta k (theta k + delta).
Proof.
  intros theta k delta.
  apply functional_extensionality; intro j.
  unfold QuantumJacobianKernel.shift, setp, Jacobian.setp.
  destruct (Nat.eqb j k) eqn:H; [apply Nat.eqb_eq in H; subst; reflexivity | reflexivity].
Qed.

Lemma run_setp_irrel :
  forall gs theta k t,
    ~ In k (gparams gs) ->
    forall v, run (setp theta k t) gs v = run theta gs v.
Proof.
  intros gs theta k t Hn v.
  apply run_irrel. intros j Hj. unfold setp, Jacobian.setp.
  destruct (Nat.eqb j k) eqn:H; [| reflexivity].
  apply Nat.eqb_eq in H. subst. contradiction.
Qed.

(** A circuit: gates with pairwise distinct parameters, an encoding of inputs
    into states, and a measured observable. *)
Record Circuit (X : Type) := {
  gates : list gate;
  gates_nodup : NoDup (gparams gates);
  observable : Observable;
  encode : X -> V
}.

Definition circuit_exp {X : Type} (C : Circuit X) (theta : nat -> R) (x : X) : R :=
  let s := run theta (gates X C) (encode X C x) in
  ip n s (ob (observable X C) s).

(** Each parameter enters the expectation value as [A + B cos t + C sin t]. *)
Theorem circuit_exp_trigonometric :
  forall (X : Type) (C : Circuit X) theta k x,
    exists A B D : R,
      forall t, circuit_exp C (setp theta k t) x = A + B * cos t + D * sin t.
Proof.
  intros X C theta k x.
  destruct (in_dec Nat.eq_dec k (gparams (gates X C))) as [Hin | Hnin].
  - destruct (split_param _ _ Hin) as [pre [G [post E]]].
    pose proof (gates_nodup X C) as Hnd.
    rewrite E, gparams_app in Hnd. simpl in Hnd.
    pose proof (NoDup_remove_2 _ _ _ Hnd) as Hk.
    assert (Hpre : ~ In k (gparams pre))
      by (intro H; apply Hk; apply in_or_app; left; exact H).
    assert (Hpost : ~ In k (gparams post))
      by (intro H; apply Hk; apply in_or_app; right; exact H).
    set (a := run theta pre (encode X C x)).
    assert (Hs : forall t,
      run (setp theta k t) (gates X C) (encode X C x) = run theta post (rot G t a)).
    { intro t. rewrite E, run_app.
      rewrite (run_setp_irrel pre theta k t Hpre).
      cbn [run gate_apply].
      assert (Hkt : setp theta k t k = t)
        by (unfold setp, Jacobian.setp; rewrite Nat.eqb_refl; reflexivity).
      rewrite Hkt. apply run_setp_irrel. exact Hpost. }
    exists ((ip n (run theta post a) (ob (observable X C) (run theta post a)) +
             ip n (run theta post (gen G a))
                  (ob (observable X C) (run theta post (gen G a)))) / 2),
           ((ip n (run theta post a) (ob (observable X C) (run theta post a)) -
             ip n (run theta post (gen G a))
                  (ob (observable X C) (run theta post (gen G a)))) / 2),
           ((ip n (run theta post a) (ob (observable X C) (run theta post (gen G a))) +
             ip n (run theta post (gen G a))
                  (ob (observable X C) (run theta post a))) / 2).
    intro t. unfold circuit_exp. rewrite Hs.
    unfold rot.
    rewrite (run_lin2 theta post).
    rewrite (ob_lin (observable X C)).
    rewrite !ip_add_l, !ip_add_r, !ip_sc_l, !ip_sc_r.
    pose proof (sin2_cos2 (t / 2)) as Hcs. unfold Rsqr in Hcs.
    assert (Hc : cos t = cos (t / 2) * cos (t / 2) - sin (t / 2) * sin (t / 2)).
    { replace t with (2 * (t / 2)) at 1 by lra. rewrite cos_2a. unfold Rsqr. ring. }
    assert (Hn : sin t = 2 * sin (t / 2) * cos (t / 2)).
    { replace t with (2 * (t / 2)) at 1 by lra. rewrite sin_2a. ring. }
    rewrite Hc, Hn.
    set (c := cos (t / 2)) in *. set (s := sin (t / 2)) in *.
    set (p := ip n (run theta post a) (ob (observable X C) (run theta post a))).
    set (r := ip n (run theta post (gen G a))
                (ob (observable X C) (run theta post (gen G a)))).
    assert (Hz : (p + r) / 2 * (1 - (s * s + c * c)) = 0) by (rewrite Hcs; ring).
    nra.
  - exists (circuit_exp C theta x), 0, 0.
    intro t. unfold circuit_exp.
    rewrite (run_setp_irrel _ theta k t Hnin). ring.
Qed.

Lemma trig_derivative :
  forall A B D t0,
    derivable_pt_lim (fun t => A + B * cos t + D * sin t) t0
      (- B * sin t0 + D * cos t0).
Proof.
  intros A B D t0.
  assert (H1 : derivable_pt_lim (fun t => B * cos t) t0 (B * - sin t0))
    by apply derivable_pt_lim_scal, derivable_pt_lim_cos.
  assert (H2 : derivable_pt_lim (fun t => D * sin t) t0 (D * cos t0))
    by apply derivable_pt_lim_scal, derivable_pt_lim_sin.
  assert (H3 : derivable_pt_lim (fun t => A + B * cos t) t0 (0 + B * - sin t0)).
  { apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | exact H1]. }
  pose proof (derivable_pt_lim_plus _ _ _ _ _ H3 H2) as H4.
  replace (- B * sin t0 + D * cos t0) with (0 + B * - sin t0 + D * cos t0) by ring.
  exact H4.
Qed.

Lemma trig_shift :
  forall A B D t0,
    ((A + B * cos (t0 + PI / 2) + D * sin (t0 + PI / 2)) -
     (A + B * cos (t0 + - (PI / 2)) + D * sin (t0 + - (PI / 2)))) / 2 =
    - B * sin t0 + D * cos t0.
Proof.
  intros A B D t0.
  rewrite !cos_plus, !sin_plus, cos_neg, sin_neg, cos_PI2, sin_PI2.
  field.
Qed.

(** Exact parameter-shift rule: the shifted difference is the derivative. *)
Theorem circuit_parameter_shift_exact :
  forall (X : Type) (C : Circuit X) theta k x,
    derivable_pt_lim (fun t => circuit_exp C (setp theta k t) x) (theta k)
      (QuantumJacobianKernel.param_shift_jacobian (circuit_exp C) theta k x).
Proof.
  intros X C theta k x.
  destruct (circuit_exp_trigonometric X C theta k x) as [A [B [D H]]].
  assert (Hf : (fun t => circuit_exp C (setp theta k t) x) =
               (fun t => A + B * cos t + D * sin t))
    by (apply functional_extensionality; intro t; apply H).
  rewrite Hf.
  unfold QuantumJacobianKernel.param_shift_jacobian.
  rewrite !shift_is_setp, !H, trig_shift.
  apply trig_derivative.
Qed.

(** ** The kernel of a circuit is its Jacobian kernel *)

(** The parameter-shift features are the exact parameter Jacobian of the
    expectation value, in the sense of the shared [Jacobian.is_jacobian]. *)
Theorem circuit_shift_is_jacobian :
  forall (X : Type) (C : Circuit X),
    Jacobian.is_jacobian (circuit_exp C)
      (fun theta k x =>
        QuantumJacobianKernel.param_shift_jacobian (circuit_exp C) theta k x).
Proof.
  intros X C theta k x. apply circuit_parameter_shift_exact.
Qed.

(** For every circuit, the parameter-shift kernel is the inner product of the
    true parameter gradients of the circuit's expectation value. *)
Theorem circuit_qntk_is_jacobian_kernel :
  forall (X : Type) (C : Circuit X) theta P,
    exists D : nat -> X -> R,
      (forall k x,
        derivable_pt_lim (fun t => circuit_exp C (setp theta k t) x) (theta k)
          (D k x)) /\
      (forall x y,
        QuantumJacobianKernel.qntk (circuit_exp C) theta P x y =
        Jacobian.jacobian_kernel D P x y).
Proof.
  intros X C theta P.
  exists (fun k x =>
    QuantumJacobianKernel.param_shift_jacobian (circuit_exp C) theta k x).
  split.
  - intros k x. apply circuit_parameter_shift_exact.
  - intros x y. reflexivity.
Qed.

End Model.

(** ** A concrete circuit inside the model: one qubit, RY encoding, Z readout *)

Definition ry_generator : Generator 2.
Proof.
  refine {| gen := fun v i => match i with
                              | 0%nat => - v 1%nat
                              | 1%nat => v 0%nat
                              | _ => 0
                              end |}.
  - intros c d a b. apply functional_extensionality; intro i.
    destruct i as [| [| i]]; unfold vadd, vsc; ring.
  - intros u v. cbn. ring.
  - intros u v. cbn. ring.
Defined.

Definition z_observable : Observable 2.
Proof.
  refine {| ob := fun v i => match i with
                             | 0%nat => v 0%nat
                             | 1%nat => - v 1%nat
                             | _ => 0
                             end |}.
  - intros c d a b. apply functional_extensionality; intro i.
    destruct i as [| [| i]]; unfold vadd, vsc; ring.
  - intros u v. cbn. ring.
Defined.

Definition ry_encode (x : R) : V :=
  fun i => match i with
           | 0%nat => cos (x / 2)
           | 1%nat => sin (x / 2)
           | _ => 0
           end.

Definition qubit_model : Circuit 2 R.
Proof.
  refine {| gates := [Par 2 0%nat ry_generator];
            observable := z_observable;
            encode := ry_encode |}.
  simpl. constructor; [intros [] | constructor].
Defined.

Theorem qubit_model_closed_form :
  forall theta x, circuit_exp 2 qubit_model theta x = cos (theta 0%nat + x).
Proof.
  intros theta x.
  unfold circuit_exp. simpl. unfold rot, vadd, vsc, ry_encode. cbn.
  replace (theta 0%nat + x) with (theta 0%nat / 2 + x / 2 + (theta 0%nat / 2 + x / 2))
    by lra.
  rewrite cos_plus, cos_plus, sin_plus. ring.
Qed.

Theorem qubit_model_agrees_with_qubit_circuit :
  forall theta x,
    circuit_exp 2 qubit_model theta x =
    QuantumJacobianKernel.qubit_circuit (theta 0%nat) x.
Proof.
  intros theta x.
  rewrite qubit_model_closed_form, QuantumJacobianKernel.qubit_circuit_closed_form.
  rewrite Rplus_comm. reflexivity.
Qed.

(** The shift rule for the earlier [qubit_circuit] and its product circuits is
    an instance of the same exact rule. *)
Lemma product_circuit_setp :
  forall m theta k t x,
    QuantumJacobianKernel.product_circuit m (setp theta k t) x =
    QuantumJacobianKernel.product_circuit m theta x +
    (if Nat.ltb k m then cos (t + x) - cos (theta k + x) else 0).
Proof.
  intros m theta k t x.
  assert (H : setp theta k t = QuantumJacobianKernel.shift theta k (t - theta k)).
  { rewrite shift_is_setp. replace (theta k + (t - theta k)) with t by ring.
    reflexivity. }
  rewrite H, QuantumJacobianKernel.product_circuit_shift.
  replace (theta k + (t - theta k) + x) with (t + x) by ring.
  reflexivity.
Qed.

Theorem product_circuit_parameter_shift_exact :
  forall m theta k x,
    derivable_pt_lim
      (fun t => QuantumJacobianKernel.product_circuit m (setp theta k t) x)
      (theta k)
      (QuantumJacobianKernel.param_shift_jacobian
        (QuantumJacobianKernel.product_circuit m) theta k x).
Proof.
  intros m theta k x.
  rewrite QuantumJacobianKernel.product_circuit_jacobian.
  destruct (Nat.ltb k m) eqn:H.
  - assert (Hf : (fun t => QuantumJacobianKernel.product_circuit m (setp theta k t) x) =
      (fun t => (QuantumJacobianKernel.product_circuit m theta x - cos (theta k + x)) +
                cos x * cos t + (- sin x) * sin t)).
    { apply functional_extensionality; intro t.
      rewrite product_circuit_setp, H, cos_plus. ring. }
    rewrite Hf.
    pose proof (trig_derivative
      (QuantumJacobianKernel.product_circuit m theta x - cos (theta k + x))
      (cos x) (- sin x) (theta k)) as D.
    replace (- sin (theta k + x)) with (- cos x * sin (theta k) + - sin x * cos (theta k))
      by (rewrite sin_plus; ring).
    exact D.
  - assert (Hf : (fun t => QuantumJacobianKernel.product_circuit m (setp theta k t) x) =
      (fun _ => QuantumJacobianKernel.product_circuit m theta x)).
    { apply functional_extensionality; intro t.
      rewrite product_circuit_setp, H. ring. }
    rewrite Hf. apply derivable_pt_lim_const.
Qed.

End QuantumCircuit.
