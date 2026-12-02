(* Gram quadratic forms, positive semidefinite kernels and their closure
   rules, and the shared notion of an infinite-size kernel limit. *)

From Stdlib Require Import Reals List Ring Lra.
Import ListNotations.

Local Open Scope R_scope.

(* Finite Gram quadratic forms over any input type [A], with positive
   semidefiniteness closed under sums, nonnegative scalings and rank-one
   kernels. *)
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

End GramKernel.

(* Shared infinite-size notion: a size-indexed family of kernels (for example
   indexed by network width or qubit count) converges pointwise to a limiting
   kernel when, for every pair of inputs, the real sequence converges. *)
Module InfiniteLimit.

Definition kernel_converges {A : Type}
    (Kn : nat -> A -> A -> R) (K : A -> A -> R) : Prop :=
  forall x y, Un_cv (fun n => Kn n x y) (K x y).

(* A family that is eventually exactly equal to its limit converges. *)
Theorem eventually_constant_converges :
  forall {A : Type} (Kn : nat -> A -> A -> R) (K : A -> A -> R),
    (forall x y, exists N, forall n, (N <= n)%nat -> Kn n x y = K x y) ->
    kernel_converges Kn K.
Proof.
  intros A Kn K H x y eps Heps.
  destruct (H x y) as [N HN].
  exists N. intros n Hn.
  unfold R_dist.
  rewrite (HN n Hn), Rminus_diag_eq, Rabs_R0 by reflexivity.
  exact Heps.
Qed.

End InfiniteLimit.
