(*
  Harmonic and finite Dirichlet-series kernel scaffold.

  This compact Coq development verifies properties of the harmonic feature
  1/(n+1) and a finite Dirichlet-series kernel built from reciprocal powers.
  The latter is a finite partial sum model, not the analytic continuation of
  the Riemann zeta function and does not address its zeros.
*)

From Stdlib Require Import Reals List Ring.
Import ListNotations.

Local Open Scope R_scope.

Module ZetaKernel.

Definition feature := nat -> R.

(* Harmonic feature map: large indices contribute less. *)
Definition zeta_feature (n : nat) : R := / INR (S n).

Definition kernel_of (phi : feature) (m n : nat) : R :=
  phi m * phi n.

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

Fixpoint feature_sum (phi : feature) (xs : list nat) (cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' => c * phi x + feature_sum phi xs' cs'
  | _, _ => 0
  end.

Fixpoint kernel_row_sum
    (phi : feature) (x : nat) (ys : list nat) (ds : list R) : R :=
  match ys, ds with
  | y :: ys', d :: ds' => d * kernel_of phi x y + kernel_row_sum phi x ys' ds'
  | _, _ => 0
  end.

Fixpoint kernel_cross_quadratic
    (phi : feature) (ys : list nat) (ds : list R)
    (xs : list nat) (cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' =>
      c * kernel_row_sum phi x ys ds +
      kernel_cross_quadratic phi ys ds xs' cs'
  | _, _ => 0
  end.

Definition kernel_quadratic (phi : feature) (xs : list nat) (cs : list R) : R :=
  kernel_cross_quadratic phi xs cs xs cs.

Theorem kernel_row_sum_as_feature_product :
  forall phi x ys ds,
    kernel_row_sum phi x ys ds = phi x * feature_sum phi ys ds.
Proof.
  intros phi x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds].
    + simpl. ring.
    + simpl. rewrite IH. unfold kernel_of. ring.
Qed.

Theorem kernel_cross_quadratic_as_product :
  forall (phi : feature) (ys : list nat) (ds : list R)
    (xs : list nat) (cs : list R),
    kernel_cross_quadratic phi ys ds xs cs =
    feature_sum phi xs cs * feature_sum phi ys ds.
Proof.
  intros phi ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs].
    + simpl. ring.
    + simpl.
      rewrite kernel_row_sum_as_feature_product.
      rewrite IH.
      unfold kernel_of.
      ring.
Qed.

Theorem kernel_quadratic_as_square :
  forall (phi : feature) (xs : list nat) (cs : list R),
    kernel_quadratic phi xs cs =
    feature_sum phi xs cs * feature_sum phi xs cs.
Proof.
  intros phi xs cs.
  unfold kernel_quadratic.
  apply kernel_cross_quadratic_as_product.
Qed.

Theorem kernel_quadratic_nonnegative :
  forall (phi : feature) (xs : list nat) (cs : list R),
    0 <= kernel_quadratic phi xs cs.
Proof.
  intros phi xs cs.
  rewrite kernel_quadratic_as_square.
  apply Rle_0_sqr.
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

Fixpoint kernel_row_sum_for
    (K : nat -> nat -> R) (x : nat) (ys : list nat) (ds : list R) : R :=
  match ys, ds with
  | y :: ys', d :: ds' => d * K x y + kernel_row_sum_for K x ys' ds'
  | _, _ => 0
  end.

Fixpoint kernel_cross_quadratic_for
    (K : nat -> nat -> R) (ys : list nat) (ds : list R)
    (xs : list nat) (cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' =>
      c * kernel_row_sum_for K x ys ds +
      kernel_cross_quadratic_for K ys ds xs' cs'
  | _, _ => 0
  end.

Definition kernel_quadratic_for
    (K : nat -> nat -> R) (xs : list nat) (cs : list R) : R :=
  kernel_cross_quadratic_for K xs cs xs cs.

Theorem kernel_row_sum_for_rank_one :
  forall phi x ys ds,
    kernel_row_sum_for (kernel_of phi) x ys ds =
    kernel_row_sum phi x ys ds.
Proof.
  intros phi x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; reflexivity.
  - destruct ds as [| d ds].
    + reflexivity.
    + simpl. rewrite IH. reflexivity.
Qed.

Theorem kernel_cross_quadratic_for_rank_one :
  forall phi ys ds xs cs,
    kernel_cross_quadratic_for (kernel_of phi) ys ds xs cs =
    kernel_cross_quadratic phi ys ds xs cs.
Proof.
  intros phi ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; reflexivity.
  - destruct cs as [| c cs].
    + reflexivity.
    + simpl.
      rewrite kernel_row_sum_for_rank_one, IH.
      reflexivity.
Qed.

Theorem kernel_quadratic_for_rank_one :
  forall phi xs cs,
    kernel_quadratic_for (kernel_of phi) xs cs =
    kernel_quadratic phi xs cs.
Proof.
  intros phi xs cs.
  unfold kernel_quadratic_for, kernel_quadratic.
  apply kernel_cross_quadratic_for_rank_one.
Qed.

Theorem kernel_row_sum_for_add :
  forall K1 K2 x ys ds,
    kernel_row_sum_for (fun m n => K1 m n + K2 m n) x ys ds =
    kernel_row_sum_for K1 x ys ds + kernel_row_sum_for K2 x ys ds.
Proof.
  intros K1 K2 x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds].
    + simpl. ring.
    + simpl. rewrite IH. ring.
Qed.

Theorem kernel_cross_quadratic_for_add :
  forall K1 K2 xs cs,
    forall ys ds,
    kernel_cross_quadratic_for (fun m n => K1 m n + K2 m n) ys ds xs cs =
    kernel_cross_quadratic_for K1 ys ds xs cs +
    kernel_cross_quadratic_for K2 ys ds xs cs.
Proof.
  intros K1 K2 xs cs ys ds.
  revert cs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs].
    + simpl. ring.
    + simpl. rewrite kernel_row_sum_for_add, IH. ring.
Qed.

Theorem kernel_quadratic_for_add :
  forall K1 K2 xs cs,
    kernel_quadratic_for (fun m n => K1 m n + K2 m n) xs cs =
    kernel_quadratic_for K1 xs cs + kernel_quadratic_for K2 xs cs.
Proof.
  intros K1 K2 xs cs.
  unfold kernel_quadratic_for.
  apply kernel_cross_quadratic_for_add.
Qed.

Theorem kernel_row_sum_for_zero :
  forall x ys ds,
    kernel_row_sum_for (fun _ _ => 0) x ys ds = 0.
Proof.
  intros x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; reflexivity.
  - destruct ds as [| d ds].
    + reflexivity.
    + simpl. rewrite IH. ring.
Qed.

Theorem kernel_cross_quadratic_for_zero :
  forall ys ds xs cs,
    kernel_cross_quadratic_for (fun _ _ => 0) ys ds xs cs = 0.
Proof.
  intros ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; reflexivity.
  - destruct cs as [| c cs].
    + reflexivity.
    + simpl. rewrite kernel_row_sum_for_zero, IH. ring.
Qed.

Theorem kernel_quadratic_for_zero :
  forall xs cs, kernel_quadratic_for (fun _ _ => 0) xs cs = 0.
Proof.
  intros xs cs.
  unfold kernel_quadratic_for.
  apply kernel_cross_quadratic_for_zero.
Qed.

(* A finite Dirichlet-series kernel: the cutoff-N sum of rank-one features
   (k+1)^(-m) (k+1)^(-n), for 0 <= k < N. *)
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
