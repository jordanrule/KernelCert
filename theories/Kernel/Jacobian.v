(* Jacobians, Jacobian (tangent) kernels, and their infinite-size limits.

   This file collects everything the NTK and quantum NTK tracks share:

   1. Parameter Jacobians: partial derivatives of a model with respect to its
      parameters, and their linearity.
   2. The Jacobian kernel K(x,y) = sum_k J_k(x) J_k(y): symmetric, positive
      semidefinite, Cauchy-Schwarz, rescaling, additivity over parameter blocks.
   3. Training-time constancy when the Jacobian does not depend on parameters,
      with linear-in-parameters models as the main example.
   4. Infinite-size limits: feature convergence implies kernel convergence, and
      averaging over [n] neurons converges (Cesaro) when per-neuron
      contributions converge. *)

From Stdlib Require Import Reals Lra Psatz Lia Ring FunctionalExtensionality.
From KernelCert.Kernel Require Import Core.

Local Open Scope R_scope.

Module Jacobian.

Import GramKernel.

(** ** 1. Parameter Jacobians *)

Definition params := nat -> R.

(* [theta] with its [k]-th coordinate replaced by [t]. *)
Definition setp (theta : params) (k : nat) (t : R) : params :=
  fun j => if Nat.eqb j k then t else theta j.

(* [J theta k x] is the partial derivative of [f theta x] in parameter [k]. *)
Definition is_jacobian {X : Type}
    (f : params -> X -> R) (J : params -> nat -> X -> R) : Prop :=
  forall theta k x,
    derivable_pt_lim (fun t => f (setp theta k t) x) (theta k) (J theta k x).

Theorem jacobian_unique :
  forall (X : Type) (f : params -> X -> R) J1 J2,
    is_jacobian f J1 -> is_jacobian f J2 ->
    forall theta k x, J1 theta k x = J2 theta k x.
Proof.
  intros X f J1 J2 H1 H2 theta k x.
  exact (uniqueness_limite _ _ _ _ (H1 theta k x) (H2 theta k x)).
Qed.

(* Rescaling the output (for example, attenuating by noise) rescales J. *)
Theorem jacobian_scale :
  forall (X : Type) (f : params -> X -> R) J (c : R),
    is_jacobian f J ->
    is_jacobian (fun theta x => c * f theta x)
                (fun theta k x => c * J theta k x).
Proof.
  intros X f J c H theta k x.
  exact (derivable_pt_lim_scal
    (fun t => f (setp theta k t) x) c (theta k) (J theta k x) (H theta k x)).
Qed.

Theorem jacobian_add :
  forall (X : Type) (f g : params -> X -> R) Jf Jg,
    is_jacobian f Jf -> is_jacobian g Jg ->
    is_jacobian (fun theta x => f theta x + g theta x)
                (fun theta k x => Jf theta k x + Jg theta k x).
Proof.
  intros X f g Jf Jg Hf Hg theta k x.
  exact (derivable_pt_lim_plus
    (fun t => f (setp theta k t) x) (fun t => g (setp theta k t) x)
    (theta k) _ _ (Hf theta k x) (Hg theta k x)).
Qed.

(** ** 2. The Jacobian kernel *)

(* [jacobian_kernel J P x y = sum_{k<P} J k x * J k y]: the inner product of
   the Jacobian features of [x] and [y] over [P] parameters. *)
Fixpoint jacobian_kernel {X : Type} (J : nat -> X -> R) (P : nat) (x y : X) : R :=
  match P with
  | O => 0
  | S k => jacobian_kernel J k x y + J k x * J k y
  end.

Theorem jacobian_kernel_symmetric :
  forall (X : Type) (J : nat -> X -> R) P x y,
    jacobian_kernel J P x y = jacobian_kernel J P y x.
Proof.
  intros X J P x y.
  induction P as [| k IH]; simpl; [reflexivity |].
  rewrite IH. ring.
Qed.

Theorem jacobian_kernel_psd :
  forall (X : Type) (J : nat -> X -> R) P, psd (jacobian_kernel J P).
Proof.
  intros X J P.
  induction P as [| k IH].
  - apply psd_zero.
  - change (psd (fun m n => jacobian_kernel J k m n + rank_one (J k) m n)).
    apply psd_add; [exact IH | apply psd_rank_one].
Qed.

Theorem jacobian_kernel_diagonal_nonnegative :
  forall (X : Type) (J : nat -> X -> R) P x,
    0 <= jacobian_kernel J P x x.
Proof.
  intros X J P x.
  induction P as [| k IH]; simpl; [lra |].
  nra.
Qed.

(* Each step adds a square, so the quadratic form in [t] stays nonnegative. *)
Lemma jacobian_kernel_pencil_nonnegative :
  forall (X : Type) (J : nat -> X -> R) P x y t,
    0 <= t * t * jacobian_kernel J P x x
         + 2 * t * jacobian_kernel J P x y
         + jacobian_kernel J P y y.
Proof.
  intros X J P x y t.
  induction P as [| k IH]; simpl; [lra |].
  pose proof (pow2_ge_0 (t * J k x + J k y)).
  nra.
Qed.

(* Cauchy-Schwarz: similarity never exceeds the geometric mean of the
   self-similarities. *)
Theorem jacobian_kernel_cauchy_schwarz :
  forall (X : Type) (J : nat -> X -> R) P x y,
    (jacobian_kernel J P x y) ^ 2 <=
    jacobian_kernel J P x x * jacobian_kernel J P y y.
Proof.
  intros X J P x y.
  set (a := jacobian_kernel J P x x).
  set (b := jacobian_kernel J P x y).
  set (c := jacobian_kernel J P y y).
  assert (Ha : 0 <= a) by apply jacobian_kernel_diagonal_nonnegative.
  assert (Hc : 0 <= c) by apply jacobian_kernel_diagonal_nonnegative.
  assert (Hp : forall t, 0 <= t * t * a + 2 * t * b + c)
    by (intro t; apply jacobian_kernel_pencil_nonnegative).
  destruct (Rle_lt_or_eq_dec 0 a Ha) as [Hapos | Hazero].
  - specialize (Hp (- b / a)).
    assert (Heq : (- b / a) * (- b / a) * a + 2 * (- b / a) * b + c =
                  (a * c - b ^ 2) / a) by (field; lra).
    rewrite Heq in Hp.
    apply Rmult_le_compat_r with (r := a) in Hp; [| lra].
    replace ((a * c - b ^ 2) / a * a) with (a * c - b ^ 2) in Hp
      by (field; lra).
    lra.
  - rewrite <- Hazero.
    destruct (Req_dec b 0) as [Hb | Hb].
    + rewrite Hb. lra.
    + exfalso.
      specialize (Hp (- (c + 1) / (2 * b))).
      assert (Heq : (- (c + 1) / (2 * b)) * (- (c + 1) / (2 * b)) * a
                    + 2 * (- (c + 1) / (2 * b)) * b + c = -1).
      { rewrite <- Hazero. field. exact Hb. }
      lra.
Qed.

(* Rescaling every Jacobian feature by [c] rescales the kernel by [c^2]. *)
Theorem jacobian_kernel_scale :
  forall (X : Type) (J : nat -> X -> R) (c : R) P x y,
    jacobian_kernel (fun k z => c * J k z) P x y =
    c * c * jacobian_kernel J P x y.
Proof.
  intros X J c P x y.
  induction P as [| k IH]; simpl; [ring |].
  rewrite IH. ring.
Qed.

(* Parameters can be split into blocks (for example, neurons or layers); the
   kernel is the sum of the block kernels. *)
Theorem jacobian_kernel_split :
  forall (X : Type) (J : nat -> X -> R) P Q x y,
    jacobian_kernel J (P + Q) x y =
    jacobian_kernel J P x y + jacobian_kernel (fun k => J (P + k)%nat) Q x y.
Proof.
  intros X J P Q x y.
  induction Q as [| q IH].
  - rewrite Nat.add_0_r. simpl. ring.
  - rewrite Nat.add_succ_r. simpl. rewrite IH. ring.
Qed.

(** ** 3. Training-time constancy *)

(* The tangent kernel of a Jacobian family [Jac] evaluated at parameters [theta]. *)
Definition tangent_kernel {Theta X : Type} (Jac : Theta -> nat -> X -> R)
    (P : nat) (theta : Theta) : X -> X -> R :=
  jacobian_kernel (Jac theta) P.

(* If the Jacobian does not depend on the parameters, the kernel is the same
   at every point of any training trajectory. *)
Theorem tangent_kernel_constant_along_training :
  forall (Theta X : Type) (Jac : Theta -> nat -> X -> R) P,
    (forall th1 th2 k x, Jac th1 k x = Jac th2 k x) ->
    forall (theta_t : nat -> Theta) t1 t2 x y,
      tangent_kernel Jac P (theta_t t1) x y =
      tangent_kernel Jac P (theta_t t2) x y.
Proof.
  intros Theta X Jac P Hindep theta_t t1 t2 x y.
  unfold tangent_kernel.
  assert (H : Jac (theta_t t1) = Jac (theta_t t2)).
  { apply functional_extensionality; intro k.
    apply functional_extensionality; intro z.
    apply Hindep. }
  rewrite H. reflexivity.
Qed.

(* Models that are linear in their parameters, f = sum_k theta_k phi_k(x), are
   the idealized "lazy" regime that wide networks approach during training. *)
Fixpoint linear_model {X : Type} (phi : nat -> X -> R) (P : nat)
    (theta : params) (x : X) : R :=
  match P with
  | O => 0
  | S k => linear_model phi k theta x + theta k * phi k x
  end.

Definition linear_jacobian {X : Type} (phi : nat -> X -> R) (P : nat)
    (_ : params) (k : nat) (x : X) : R :=
  if Nat.ltb k P then phi k x else 0.

Theorem linear_model_jacobian :
  forall (X : Type) (phi : nat -> X -> R) P,
    is_jacobian (linear_model phi P) (linear_jacobian phi P).
Proof.
  intros X phi P theta k x.
  induction P as [| P IH].
  - unfold linear_jacobian. simpl.
    replace (fun t => 0) with (fct_cte 0) by reflexivity.
    apply derivable_pt_lim_const.
  - unfold linear_jacobian in *. simpl linear_model.
    assert (Hterm : derivable_pt_lim
      (fun t => setp theta k t P * phi P x) (theta k)
      (if Nat.eqb P k then phi P x else 0)).
    { unfold setp.
      destruct (Nat.eqb P k) eqn:E.
      - apply Nat.eqb_eq in E. subst P.
        cbv iota.
        pose proof (derivable_pt_lim_scal id (phi k x) (theta k) 1
          (derivable_pt_lim_id (theta k))) as H.
        rewrite Rmult_1_r in H.
        replace (fun t => t * phi k x) with (mult_real_fct (phi k x) id)
          by (apply functional_extensionality; intro t;
              unfold mult_real_fct, id; ring).
        exact H.
      - cbv iota.
        replace (fun t => theta P * phi P x) with (fct_cte (theta P * phi P x))
          by reflexivity.
        apply derivable_pt_lim_const. }
    pose proof (derivable_pt_lim_plus _ _ _ _ _ IH Hterm) as H.
    replace (if Nat.ltb k (S P) then phi k x else 0)
      with ((if Nat.ltb k P then phi k x else 0) +
            (if Nat.eqb P k then phi P x else 0)); [exact H |].
    destruct (Nat.eqb P k) eqn:E1.
    + apply Nat.eqb_eq in E1. subst P.
      rewrite (proj2 (Nat.ltb_ge k k)) by lia.
      rewrite (proj2 (Nat.ltb_lt k (S k))) by lia. ring.
    + apply Nat.eqb_neq in E1.
      destruct (Nat.ltb k P) eqn:E2.
      * apply Nat.ltb_lt in E2.
        rewrite (proj2 (Nat.ltb_lt k (S P))) by lia. ring.
      * apply Nat.ltb_ge in E2.
        rewrite (proj2 (Nat.ltb_ge k (S P))) by lia. ring.
Qed.

(* So its tangent kernel is the same at every parameter value. *)
Theorem linear_model_kernel_constant :
  forall (X : Type) (phi : nat -> X -> R) P theta1 theta2 x y,
    tangent_kernel (linear_jacobian phi P) P theta1 x y =
    tangent_kernel (linear_jacobian phi P) P theta2 x y.
Proof.
  intros. reflexivity.
Qed.

(** ** 4. Infinite-size limits *)

Import InfiniteLimit.

(* If every Jacobian feature converges as the size grows, so does the kernel. *)
Theorem jacobian_kernel_converges :
  forall (X : Type) (Jn : nat -> nat -> X -> R) (J : nat -> X -> R) P,
    (forall k x, Un_cv (fun n => Jn n k x) (J k x)) ->
    kernel_converges (fun n => jacobian_kernel (Jn n) P) (jacobian_kernel J P).
Proof.
  intros X Jn J P Hfeat x y.
  induction P as [| k IH]; simpl.
  - intros eps Heps. exists 0%nat. intros n _.
    unfold R_dist. rewrite Rminus_diag_eq by reflexivity.
    rewrite Rabs_R0. exact Heps.
  - exact (CV_plus _ _ _ _ IH (CV_mult _ _ _ _ (Hfeat k x) (Hfeat k y))).
Qed.

(* Width-averaged kernel: [n] neurons, each contributing [g k x * g k y],
   normalized by the width. *)
Definition mean_kernel {X : Type} (g : nat -> X -> R) (n : nat) (x y : X) : R :=
  jacobian_kernel g n x y / INR n.

Theorem mean_kernel_identical_neurons :
  forall (X : Type) (g0 : X -> R) n x y,
    (0 < n)%nat ->
    mean_kernel (fun _ => g0) n x y = g0 x * g0 y.
Proof.
  intros X g0 n x y Hn.
  unfold mean_kernel.
  assert (Hsum : jacobian_kernel (fun _ => g0) n x y = INR n * (g0 x * g0 y)).
  { clear Hn. induction n as [| k IH]; [simpl; ring |].
    cbn [jacobian_kernel]. rewrite IH, S_INR. ring. }
  rewrite Hsum.
  assert (INR n <> 0) by (apply not_0_INR; lia).
  field. assumption.
Qed.

Section Cesaro.

Variable a : nat -> R.

Fixpoint msum (n : nat) : R :=
  match n with O => 0 | S k => msum k + a k end.

Fixpoint asum (n : nat) : R :=
  match n with O => 0 | S k => asum k + Rabs (a k) end.

Lemma msum_abs : forall n, Rabs (msum n) <= asum n.
Proof.
  induction n as [| k IH]; simpl; [rewrite Rabs_R0; lra |].
  pose proof (Rabs_triang (msum k) (a k)). lra.
Qed.

Lemma asum_nonneg : forall n, 0 <= asum n.
Proof.
  induction n as [| k IH]; simpl; [lra |].
  pose proof (Rabs_pos (a k)). lra.
Qed.

Lemma asum_tail :
  forall N eps,
    (forall k, (N <= k)%nat -> Rabs (a k) < eps) ->
    forall d, asum (N + d) <= asum N + INR d * eps.
Proof.
  intros N eps Hk d.
  induction d as [| d IH].
  - simpl. rewrite Nat.add_0_r. lra.
  - rewrite Nat.add_succ_r. simpl asum. rewrite S_INR.
    pose proof (Hk (N + d)%nat ltac:(lia)). lra.
Qed.

End Cesaro.

(* Cesaro: the average of a convergent sequence converges to the same limit. *)
Theorem cesaro_mean :
  forall (a : nat -> R) (L : R),
    Un_cv a L ->
    Un_cv (fun n => msum a n / INR n) L.
Proof.
  intros a L Ha eps Heps.
  set (b := fun k => a k - L).
  assert (Hmb : forall n, msum a n - INR n * L = msum b n).
  { induction n as [| k IH]; [simpl; ring |].
    cbn [msum]. rewrite S_INR.
    assert (Hbk : b k = a k - L) by reflexivity. lra. }
  destruct (Ha (eps / 2) ltac:(lra)) as [N HN].
  assert (Hb : forall k, (N <= k)%nat -> Rabs (b k) < eps / 2).
  { intros k Hk. exact (HN k Hk). }
  set (A := asum b N).
  pose proof (asum_nonneg b N) as HA.
  change (0 <= A) in HA.
  destruct (INR_unbounded (2 * A / eps + 1)) as [M HM].
  exists (Nat.max N M). intros n Hn.
  assert (HnN : (N <= n)%nat) by lia.
  assert (HnM : (M <= n)%nat) by lia.
  pose proof (le_INR M n HnM) as HMn.
  assert (HA2 : 0 <= 2 * A / eps).
  { unfold Rdiv. apply Rmult_le_pos; [lra |].
    left. apply Rinv_0_lt_compat. exact Heps. }
  assert (Hnpos : 0 < INR n) by lra.
  assert (Hbig : 2 * A < INR n * eps).
  { assert (Hlt : 2 * A / eps < INR n - 1) by lra.
    pose proof (Rmult_lt_compat_r eps _ _ Heps Hlt) as H.
    assert (Hd : 2 * A / eps * eps = 2 * A) by (field; lra).
    lra. }
  assert (Hdn : n = (N + (n - N))%nat) by lia.
  pose proof (asum_tail b N (eps / 2) Hb (n - N)) as Htail.
  rewrite <- Hdn in Htail.
  fold A in Htail.
  pose proof (msum_abs b n) as Habs.
  assert (HdN : INR (n - N) <= INR n) by (apply le_INR; lia).
  pose proof (Rmult_le_compat_r (eps / 2) _ _ ltac:(lra) HdN) as Hm.
  assert (Hsmall : Rabs (msum b n) < INR n * eps) by nra.
  unfold R_dist.
  replace (msum a n / INR n - L) with (msum b n * / INR n).
  2: { assert (Hs : msum a n = msum b n + INR n * L) by (pose proof (Hmb n); lra).
       rewrite Hs. field. lra. }
  rewrite Rabs_mult, (Rabs_pos_eq (/ INR n))
    by (left; apply Rinv_0_lt_compat; exact Hnpos).
  apply Rmult_lt_reg_r with (r := INR n); [exact Hnpos |].
  replace (Rabs (msum b n) * / INR n * INR n) with (Rabs (msum b n))
    by (field; lra).
  lra.
Qed.

(* Per-neuron kernel contributions that converge give a converging width mean. *)
Theorem mean_kernel_converges :
  forall (X : Type) (g : nat -> X -> R) (K : X -> X -> R),
    (forall x y, Un_cv (fun k => g k x * g k y) (K x y)) ->
    kernel_converges (mean_kernel g) K.
Proof.
  intros X g K H x y.
  assert (E : forall n, mean_kernel g n x y = msum (fun k => g k x * g k y) n / INR n).
  { intro n. unfold mean_kernel.
    assert (Hs : forall m, jacobian_kernel g m x y = msum (fun k => g k x * g k y) m).
    { induction m as [| m IH]; simpl; [reflexivity |]. rewrite IH. reflexivity. }
    rewrite Hs. reflexivity. }
  intros eps Heps.
  destruct (cesaro_mean _ _ (H x y) eps Heps) as [N HN].
  exists N. intros n Hn. rewrite E. exact (HN n Hn).
Qed.

End Jacobian.
