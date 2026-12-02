(* Finite real feature kernels and Gram quadratic forms on natural indices. *)

From Stdlib Require Import Reals List Ring Lra.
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

(* Index-polymorphic Gram forms: the same finite quadratic form over any
   input type [A].  The NTK and quantum Jacobian tracks use this layer
   because their inputs are real numbers rather than natural indices. *)
Module GramKernel.

Fixpoint gram_row {A : Type}
    (K : A -> A -> R) (x : A) (ys : list A) (ds : list R) : R :=
  match ys, ds with
  | y :: ys', d :: ds' => d * K x y + gram_row K x ys' ds'
  | _, _ => 0
  end.

Fixpoint gram_cross {A : Type}
    (K : A -> A -> R) (ys : list A) (ds : list R)
    (xs : list A) (cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' => c * gram_row K x ys ds + gram_cross K ys ds xs' cs'
  | _, _ => 0
  end.

Definition gram_quadratic {A : Type}
    (K : A -> A -> R) (xs : list A) (cs : list R) : R :=
  gram_cross K xs cs xs cs.

Definition psd {A : Type} (K : A -> A -> R) : Prop :=
  forall xs cs, 0 <= gram_quadratic K xs cs.

Fixpoint lin_sum {A : Type} (f : A -> R) (xs : list A) (cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' => c * f x + lin_sum f xs' cs'
  | _, _ => 0
  end.

Definition rank_one {A : Type} (f : A -> R) (x y : A) : R := f x * f y.

Theorem gram_row_rank_one :
  forall (A : Type) (f : A -> R) x ys ds,
    gram_row (rank_one f) x ys ds = f x * lin_sum f ys ds.
Proof.
  intros A f x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds]; simpl; [ring |].
    rewrite IH. unfold rank_one. ring.
Qed.

Theorem gram_cross_rank_one :
  forall (A : Type) (f : A -> R) ys ds xs cs,
    gram_cross (rank_one f) ys ds xs cs =
    lin_sum f xs cs * lin_sum f ys ds.
Proof.
  intros A f ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs]; simpl; [ring |].
    rewrite gram_row_rank_one, IH. ring.
Qed.

Theorem gram_quadratic_rank_one :
  forall (A : Type) (f : A -> R) xs cs,
    gram_quadratic (rank_one f) xs cs = lin_sum f xs cs * lin_sum f xs cs.
Proof.
  intros. apply gram_cross_rank_one.
Qed.

Theorem psd_rank_one : forall (A : Type) (f : A -> R), psd (rank_one f).
Proof.
  intros A f xs cs.
  rewrite gram_quadratic_rank_one. apply Rle_0_sqr.
Qed.

Theorem gram_row_add :
  forall (A : Type) (K1 K2 : A -> A -> R) x ys ds,
    gram_row (fun m n => K1 m n + K2 m n) x ys ds =
    gram_row K1 x ys ds + gram_row K2 x ys ds.
Proof.
  intros A K1 K2 x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds]; simpl; [ring |].
    rewrite IH. ring.
Qed.

Theorem gram_cross_add :
  forall (A : Type) (K1 K2 : A -> A -> R) ys ds xs cs,
    gram_cross (fun m n => K1 m n + K2 m n) ys ds xs cs =
    gram_cross K1 ys ds xs cs + gram_cross K2 ys ds xs cs.
Proof.
  intros A K1 K2 ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs]; simpl; [ring |].
    rewrite gram_row_add, IH. ring.
Qed.

Theorem gram_quadratic_add :
  forall (A : Type) (K1 K2 : A -> A -> R) xs cs,
    gram_quadratic (fun m n => K1 m n + K2 m n) xs cs =
    gram_quadratic K1 xs cs + gram_quadratic K2 xs cs.
Proof.
  intros. apply gram_cross_add.
Qed.

Theorem gram_row_scale :
  forall (A : Type) (a : R) (K : A -> A -> R) x ys ds,
    gram_row (fun m n => a * K m n) x ys ds = a * gram_row K x ys ds.
Proof.
  intros A a K x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; ring.
  - destruct ds as [| d ds]; simpl; [ring |].
    rewrite IH. ring.
Qed.

Theorem gram_cross_scale :
  forall (A : Type) (a : R) (K : A -> A -> R) ys ds xs cs,
    gram_cross (fun m n => a * K m n) ys ds xs cs =
    a * gram_cross K ys ds xs cs.
Proof.
  intros A a K ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; ring.
  - destruct cs as [| c cs]; simpl; [ring |].
    rewrite gram_row_scale, IH. ring.
Qed.

Theorem gram_quadratic_scale :
  forall (A : Type) (a : R) (K : A -> A -> R) xs cs,
    gram_quadratic (fun m n => a * K m n) xs cs = a * gram_quadratic K xs cs.
Proof.
  intros. apply gram_cross_scale.
Qed.

Theorem gram_row_zero :
  forall (A : Type) x (ys : list A) ds,
    gram_row (fun _ _ : A => 0) x ys ds = 0.
Proof.
  intros A x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; reflexivity.
  - destruct ds as [| d ds]; [reflexivity |].
    simpl. rewrite IH. ring.
Qed.

Theorem psd_zero : forall A : Type, psd (fun _ _ : A => 0).
Proof.
  intros A xs cs.
  unfold gram_quadratic.
  assert (H : forall ys ds (xs : list A) cs,
            gram_cross (fun _ _ : A => 0) ys ds xs cs = 0).
  { intros ys ds xs'.
    induction xs' as [| x xs' IH]; intros cs'.
    - destruct cs'; reflexivity.
    - destruct cs' as [| c cs']; [reflexivity |].
      simpl. rewrite gram_row_zero, IH. ring. }
  rewrite H. apply Rle_refl.
Qed.

Theorem psd_add :
  forall (A : Type) (K1 K2 : A -> A -> R),
    psd K1 -> psd K2 -> psd (fun m n => K1 m n + K2 m n).
Proof.
  intros A K1 K2 H1 H2 xs cs.
  rewrite gram_quadratic_add.
  specialize (H1 xs cs). specialize (H2 xs cs). lra.
Qed.

Theorem psd_scale :
  forall (A : Type) (a : R) (K : A -> A -> R),
    0 <= a -> psd K -> psd (fun m n => a * K m n).
Proof.
  intros A a K Ha H xs cs.
  rewrite gram_quadratic_scale.
  specialize (H xs cs). apply Rmult_le_pos; assumption.
Qed.

(* The generic form agrees with the nat-indexed form used by Riemann/Collatz. *)
Theorem gram_row_matches_finite_kernel :
  forall K x ys ds,
    gram_row K x ys ds = FiniteKernel.kernel_row_sum_for K x ys ds.
Proof.
  intros K x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; reflexivity.
  - destruct ds as [| d ds]; [reflexivity |].
    simpl. rewrite IH. reflexivity.
Qed.

Theorem gram_cross_matches_finite_kernel :
  forall K ys ds xs cs,
    gram_cross K ys ds xs cs = FiniteKernel.kernel_cross_quadratic_for K ys ds xs cs.
Proof.
  intros K ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; reflexivity.
  - destruct cs as [| c cs]; [reflexivity |].
    simpl. rewrite gram_row_matches_finite_kernel, IH. reflexivity.
Qed.

Theorem gram_quadratic_matches_finite_kernel :
  forall K xs cs,
    gram_quadratic K xs cs = FiniteKernel.kernel_quadratic_for K xs cs.
Proof.
  intros. apply gram_cross_matches_finite_kernel.
Qed.

End GramKernel.

(* Shared infinite-limit notion: a size-indexed family of kernels (width,
   qubit count, cutoff or horizon) converges pointwise to a limiting kernel. *)
Module InfiniteLimit.

Definition kernel_converges {A : Type}
    (Kn : nat -> A -> A -> R) (K : A -> A -> R) : Prop :=
  forall x y eps,
    0 < eps ->
    exists N, forall n, (N <= n)%nat -> Rabs (Kn n x y - K x y) < eps.

Theorem eventually_constant_converges :
  forall {A : Type} (Kn : nat -> A -> A -> R) (K : A -> A -> R),
    (forall x y, exists N, forall n, (N <= n)%nat -> Kn n x y = K x y) ->
    kernel_converges Kn K.
Proof.
  intros A Kn K H x y eps Heps.
  destruct (H x y) as [N HN].
  exists N. intros n Hn.
  rewrite (HN n Hn), Rminus_diag_eq, Rabs_R0 by reflexivity.
  exact Heps.
Qed.

End InfiniteLimit.
