(* Finite real feature kernels and Gram quadratic forms on natural indices. *)

From Stdlib Require Import Reals List Ring.
Import ListNotations.

Local Open Scope R_scope.

Module FiniteKernel.

Definition feature := nat -> R.

Definition kernel_of (phi : feature) (m n : nat) : R :=
  phi m * phi n.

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

End FiniteKernel.
