(*
  Harmonic and finite Dirichlet-series kernels.
  These finite real kernels do not address analytic continuation or zeros.
*)

From Stdlib Require Import Reals List Ring Lra Lia.
From KernelCert.Kernel Require Import Core.

Local Open Scope R_scope.

Module ZetaKernel.

Import FiniteKernel.

Definition zeta_feature (n : nat) : R := / INR (S n).

Definition zeta_kernel : nat -> nat -> R := kernel_of zeta_feature.

Theorem zeta_feature_positive :
  forall n, 0 < zeta_feature n.
Proof.
  intros n.
  unfold zeta_feature.
  apply Rinv_0_lt_compat.
  apply lt_0_INR.
  apply Nat.lt_0_succ.
Qed.

Theorem zeta_feature_decay :
  forall n, zeta_feature (S n) <= zeta_feature n.
Proof.
  intros n.
  unfold zeta_feature.
  apply Rinv_le_contravar.
  - apply lt_0_INR.
    apply Nat.lt_0_succ.
  - apply le_INR.
    apply Nat.le_succ_diag_r.
Qed.

Theorem zeta_kernel_symmetric :
  forall m n, zeta_kernel m n = zeta_kernel n m.
Proof.
  intros m n.
  unfold zeta_kernel, kernel_of.
  ring.
Qed.

Definition zeta_kernel_quadratic (xs : list nat) (cs : list R) : R :=
  kernel_quadratic zeta_feature xs cs.

Theorem zeta_kernel_quadratic_nonnegative :
  forall (xs : list nat) (cs : list R), 0 <= zeta_kernel_quadratic xs cs.
Proof.
  intros xs cs.
  unfold zeta_kernel_quadratic.
  apply kernel_quadratic_nonnegative.
Qed.

(* Each denominator contributes one rank-one reciprocal-power feature. *)
Definition dirichlet_feature (k n : nat) : R :=
  / INR (S k) ^ n.

Fixpoint zeta_dirichlet_partial (cutoff exponent : nat) : R :=
  match cutoff with
  | O => 0
  | S k => zeta_dirichlet_partial k exponent + / INR (S k) ^ exponent
  end.

Fixpoint zeta_dirichlet_kernel (cutoff m n : nat) : R :=
  match cutoff with
  | O => 0
  | S k =>
      zeta_dirichlet_kernel k m n +
      kernel_of (dirichlet_feature k) m n
  end.

Theorem dirichlet_feature_product :
  forall k m n,
    dirichlet_feature k m * dirichlet_feature k n =
    / INR (S k) ^ (m + n).
Proof.
  intros k m n.
  unfold dirichlet_feature.
  rewrite Nat.add_comm, pow_add.
  assert (hx : INR (S k) <> 0).
  { apply Rgt_not_eq. apply lt_0_INR. apply Nat.lt_0_succ. }
  field.
  repeat split; apply pow_nonzero; exact hx.
Qed.

Theorem zeta_dirichlet_kernel_eq_partial :
  forall cutoff m n,
    zeta_dirichlet_kernel cutoff m n =
    zeta_dirichlet_partial cutoff (m + n).
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros m n; simpl.
  - reflexivity.
  - rewrite IH.
    unfold kernel_of.
    rewrite dirichlet_feature_product.
    reflexivity.
Qed.

Theorem zeta_dirichlet_kernel_symmetric :
  forall cutoff m n,
    zeta_dirichlet_kernel cutoff m n = zeta_dirichlet_kernel cutoff n m.
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros m n; simpl.
  - reflexivity.
  - rewrite IH. unfold kernel_of. ring.
Qed.

Theorem zeta_dirichlet_kernel_quadratic_nonnegative :
  forall cutoff xs cs,
    0 <= kernel_quadratic_for (zeta_dirichlet_kernel cutoff) xs cs.
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros xs cs; simpl.
  - rewrite kernel_quadratic_for_zero. apply Rle_refl.
  - rewrite kernel_quadratic_for_add.
    apply Rplus_le_le_0_compat.
    + apply IH.
    + change (0 <= kernel_quadratic_for
        (kernel_of (dirichlet_feature cutoff)) xs cs).
      rewrite kernel_quadratic_for_rank_one.
      apply kernel_quadratic_nonnegative.
Qed.

(** ** Infinite-cutoff limit

    For exponent [m + n >= 2] the partial sums are nondecreasing and bounded
    by 2, hence converge as the cutoff grows (the limit is [zeta (m + n)];
    that identification is not formalized). *)
Lemma zeta_partial_bound :
  forall e k, (2 <= e)%nat ->
    zeta_dirichlet_partial (S k) e <= 2 - / INR (S k).
Proof.
  intros e k He. induction k as [| k IH].
  - simpl. rewrite pow1. lra.
  - change (zeta_dirichlet_partial (S (S k)) e) with
      (zeta_dirichlet_partial (S k) e + / INR (S (S k)) ^ e).
    assert (Hk : 0 < INR (S k)) by (apply lt_0_INR; lia).
    assert (Hk2 : INR (S (S k)) = INR (S k) + 1) by (rewrite S_INR at 1; ring).
    assert (Hge : INR (S (S k)) ^ 2 <= INR (S (S k)) ^ e).
    { apply Rle_pow; [| exact He]. rewrite Hk2. lra. }
    assert (Hpos : 0 < INR (S (S k))) by (rewrite Hk2; lra).
    assert (Hterm : / INR (S (S k)) ^ e <= / INR (S k) - / INR (S (S k))).
    { assert (Hp2 : 0 < INR (S (S k)) ^ 2) by (apply pow_lt; exact Hpos).
      assert (Hinv : / INR (S (S k)) ^ e <= / INR (S (S k)) ^ 2)
        by (apply Rinv_le_contravar; assumption).
      assert (Hcalc : / INR (S (S k)) ^ 2 <=
          / INR (S k) - / INR (S (S k))).
      { rewrite Hk2.
        replace (/ INR (S k) - / (INR (S k) + 1))
          with (/ (INR (S k) * (INR (S k) + 1))) by (field; lra).
        apply Rinv_le_contravar; nra. }
      lra. }
    lra.
Qed.

Theorem zeta_dirichlet_kernel_converges :
  forall m n, (2 <= m + n)%nat ->
    exists l, 1 <= l <= 2 /\
      Un_cv (fun cutoff => zeta_dirichlet_kernel cutoff m n) l.
Proof.
  intros m n Hmn.
  set (u := fun cutoff => zeta_dirichlet_kernel cutoff m n).
  assert (Hu : forall k, u k = zeta_dirichlet_partial k (m + n))
    by (intro k; apply zeta_dirichlet_kernel_eq_partial).
  assert (Hgrow : Un_growing u).
  { intro k. rewrite !Hu.
    change (zeta_dirichlet_partial (S k) (m + n)) with
      (zeta_dirichlet_partial k (m + n) + / INR (S k) ^ (m + n)).
    assert (0 < / INR (S k) ^ (m + n)).
    { apply Rinv_0_lt_compat. apply pow_lt. apply lt_0_INR. lia. }
    lra. }
  assert (Hbound : forall k, u k <= 2).
  { intro k. rewrite Hu. destruct k as [| k].
    - simpl. lra.
    - pose proof (zeta_partial_bound (m + n) k Hmn).
      pose proof (Rinv_0_lt_compat (INR (S k)) (lt_0_INR _ (Nat.lt_0_succ k))).
      lra. }
  assert (Hub : has_ub u).
  { exists 2. intros y [k ->]. apply Hbound. }
  destruct (growing_cv u Hgrow Hub) as [l Hl].
  exists l. split; [| exact Hl].
  split.
  - pose proof (growing_ineq u l Hgrow Hl 1%nat) as H1.
    rewrite Hu in H1. simpl in H1. rewrite pow1 in H1. lra.
  - assert (Hc : Un_cv (fun _ : nat => 2) 2).
    { intros eps Heps. exists 0%nat. intros j _.
      unfold R_dist. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
      exact Heps. }
    eapply (Rle_cv_lim (Un := u) (Vn := fun _ => 2)); eauto.
Qed.

End ZetaKernel.
