(*
  Finite theta-weighted Dirichlet kernel.

  This Coq development adds Gaussian weights to the finite Dirichlet feature
  kernel. It is a finite, real-valued analogue of a theta-kernel construction,
  not the adelic theta kernel used in the full Lean formalization.
*)

From Stdlib Require Import Reals Ring.
From KernelCert.Riemann Require Import Zeta.

Local Open Scope R_scope.

Module ThetaKernel.

Import ZetaKernel.

Definition theta_weight (k : nat) (t : R) : R :=
  exp (- t * INR (S k) ^ 2).

Fixpoint theta_dirichlet_partial (cutoff : nat) (t : R) (exponent : nat) : R :=
  match cutoff with
  | O => 0
  | S k =>
      theta_dirichlet_partial k t exponent +
      theta_weight k t * / INR (S k) ^ exponent
  end.

Fixpoint theta_dirichlet_kernel (cutoff : nat) (t : R) (m n : nat) : R :=
  match cutoff with
  | O => 0
  | S k =>
      theta_dirichlet_kernel k t m n +
      theta_weight k t * kernel_of (dirichlet_feature k) m n
  end.

Theorem theta_dirichlet_kernel_eq_partial :
  forall cutoff t m n,
    theta_dirichlet_kernel cutoff t m n =
    theta_dirichlet_partial cutoff t (m + n).
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros t m n.
  - reflexivity.
  - change (theta_dirichlet_kernel cutoff t m n +
      theta_weight cutoff t * kernel_of (dirichlet_feature cutoff) m n =
      theta_dirichlet_partial cutoff t (m + n) +
      theta_weight cutoff t * / INR (S cutoff) ^ (m + n)).
    rewrite IH.
    unfold kernel_of.
    rewrite dirichlet_feature_product.
    reflexivity.
Qed.

Theorem theta_dirichlet_kernel_symmetric :
  forall cutoff t m n,
    theta_dirichlet_kernel cutoff t m n =
    theta_dirichlet_kernel cutoff t n m.
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros t m n; simpl.
  - reflexivity.
  - rewrite IH.
    unfold kernel_of.
    ring.
Qed.

Theorem kernel_row_sum_for_scale :
  forall (a : R) (K : nat -> nat -> R) x ys ds,
    kernel_row_sum_for (fun m n => a * K m n) x ys ds =
    a * kernel_row_sum_for K x ys ds.
Proof.
  intros a K x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds].
    + simpl. ring.
    + simpl. rewrite IH. ring.
Qed.

Theorem kernel_cross_quadratic_for_scale :
  forall (a : R) (K : nat -> nat -> R) ys ds xs cs,
    kernel_cross_quadratic_for (fun m n => a * K m n) ys ds xs cs =
    a * kernel_cross_quadratic_for K ys ds xs cs.
Proof.
  intros a K ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs].
    + simpl. ring.
    + simpl. rewrite kernel_row_sum_for_scale, IH. ring.
Qed.

Theorem kernel_quadratic_for_scale :
  forall (a : R) (K : nat -> nat -> R) xs cs,
    kernel_quadratic_for (fun m n => a * K m n) xs cs =
    a * kernel_quadratic_for K xs cs.
Proof.
  intros a K xs cs.
  unfold kernel_quadratic_for.
  apply kernel_cross_quadratic_for_scale.
Qed.

Theorem theta_dirichlet_kernel_quadratic_nonnegative :
  forall cutoff t xs cs,
    0 <= kernel_quadratic_for (theta_dirichlet_kernel cutoff t) xs cs.
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros t xs cs; simpl.
  - rewrite kernel_quadratic_for_zero. apply Rle_refl.
  - rewrite kernel_quadratic_for_add.
    apply Rplus_le_le_0_compat.
    + apply IH.
    + change (0 <= kernel_quadratic_for
        (fun m n =>
          theta_weight cutoff t * kernel_of (dirichlet_feature cutoff) m n)
        xs cs).
      rewrite kernel_quadratic_for_scale, kernel_quadratic_for_rank_one.
      apply Rmult_le_pos.
      * unfold theta_weight. apply Rlt_le. apply exp_pos.
      * rewrite kernel_quadratic_as_square. apply Rle_0_sqr.
Qed.

Theorem theta_dirichlet_kernel_at_zero :
  forall cutoff m n,
    theta_dirichlet_kernel cutoff 0 m n =
    zeta_dirichlet_kernel cutoff m n.
Proof.
  intros cutoff.
  induction cutoff as [| cutoff IH]; intros m n; simpl.
  - reflexivity.
  - rewrite IH.
    unfold theta_weight.
    replace (- 0 * INR (S cutoff) ^ 2) with 0 by ring.
    rewrite exp_0.
    unfold kernel_of.
    ring.
Qed.

End ThetaKernel.
