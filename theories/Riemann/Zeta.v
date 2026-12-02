(*
  Harmonic and finite Dirichlet-series kernels.
  These finite real kernels do not address analytic continuation or zeros.
*)

From Stdlib Require Import Reals List Ring.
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

End ZetaKernel.
