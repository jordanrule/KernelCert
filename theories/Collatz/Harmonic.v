From Stdlib Require Import Reals List Ring Lia Lra.
From KernelCert.Kernel Require Import Core.

Local Open Scope R_scope.

Module CollatzHarmonic.

Import FiniteKernel.

Definition terras (n : nat) : nat :=
  if Nat.even n then Nat.div n 2 else Nat.div (3 * n + 1) 2.

Fixpoint iterate (steps n : nat) : nat :=
  match steps with
  | O => n
  | S k => terras (iterate k n)
  end.

Definition harmonic_feature (step n : nat) : R :=
  / INR (S (iterate step n)).

Fixpoint trajectory_kernel (horizon m n : nat) : R :=
  match horizon with
  | O => 0
  | S k =>
      trajectory_kernel k m n + kernel_of (harmonic_feature k) m n
  end.

Theorem trajectory_kernel_symmetric :
  forall horizon m n,
    trajectory_kernel horizon m n = trajectory_kernel horizon n m.
Proof.
  intros horizon.
  induction horizon as [| horizon IH]; intros m n; simpl.
  - reflexivity.
  - rewrite IH. unfold kernel_of. ring.
Qed.

Theorem trajectory_kernel_quadratic_nonnegative :
  forall horizon xs cs,
    0 <= kernel_quadratic_for (trajectory_kernel horizon) xs cs.
Proof.
  intros horizon.
  induction horizon as [| horizon IH]; intros xs cs; simpl.
  - rewrite kernel_quadratic_for_zero. apply Rle_refl.
  - rewrite kernel_quadratic_for_add.
    apply Rplus_le_le_0_compat.
    + apply IH.
    + change (0 <= kernel_quadratic_for
        (kernel_of (harmonic_feature horizon)) xs cs).
      rewrite kernel_quadratic_for_rank_one.
      apply kernel_quadratic_nonnegative.
Qed.

Definition kernel_distance (horizon m n : nat) : R :=
  trajectory_kernel horizon m m + trajectory_kernel horizon n n -
  2 * trajectory_kernel horizon m n.

Fixpoint feature_distance (horizon m n : nat) : R :=
  match horizon with
  | O => 0
  | S k =>
      feature_distance k m n +
      (harmonic_feature k m - harmonic_feature k n) ^ 2
  end.

Theorem kernel_distance_as_sum_squares :
  forall horizon m n,
    kernel_distance horizon m n = feature_distance horizon m n.
Proof.
  intros horizon.
  induction horizon as [| horizon IH]; intros m n.
  - unfold kernel_distance. simpl. ring.
  - unfold kernel_distance in *.
    simpl.
    rewrite <- IH.
    unfold kernel_of.
    ring.
Qed.

Theorem feature_distance_nonnegative :
  forall horizon m n, 0 <= feature_distance horizon m n.
Proof.
  intros horizon.
  induction horizon as [| horizon IH]; intros m n; simpl.
  - apply Rle_refl.
  - apply Rplus_le_le_0_compat.
    + apply IH.
    + apply pow2_ge_0.
Qed.

Theorem kernel_distance_nonnegative :
  forall horizon m n, 0 <= kernel_distance horizon m n.
Proof.
  intros horizon m n.
  rewrite kernel_distance_as_sum_squares.
  apply feature_distance_nonnegative.
Qed.

Theorem feature_distance_initial_bound :
  forall horizon m n,
    (0 < horizon)%nat ->
    (harmonic_feature 0 m - harmonic_feature 0 n) ^ 2 <=
      feature_distance horizon m n.
Proof.
  intros horizon.
  induction horizon as [| horizon IH]; intros m n hpos.
  - lia.
  - destruct horizon as [| k].
    + simpl. lra.
    + change ((harmonic_feature 0 m - harmonic_feature 0 n) ^ 2 <=
        feature_distance (S k) m n +
        (harmonic_feature (S k) m - harmonic_feature (S k) n) ^ 2).
      pose proof (IH m n (Nat.lt_0_succ k)).
      pose proof (pow2_ge_0
        (harmonic_feature (S k) m - harmonic_feature (S k) n)).
      lra.
Qed.

Theorem initial_feature_injective :
  forall m n, harmonic_feature 0 m = harmonic_feature 0 n -> m = n.
Proof.
  intros m n heq.
  unfold harmonic_feature in heq.
  change (/ INR (S m) = / INR (S n)) in heq.
  apply Rinv_eq_reg in heq.
  apply INR_eq in heq.
  lia.
Qed.

Theorem kernel_distance_zero_iff :
  forall horizon m n,
    (0 < horizon)%nat ->
    (kernel_distance horizon m n = 0 <-> m = n).
Proof.
  intros horizon m n hpos.
  split.
  - intros hz.
    rewrite kernel_distance_as_sum_squares in hz.
    pose proof (feature_distance_initial_bound horizon m n hpos).
    assert (heq : harmonic_feature 0 m = harmonic_feature 0 n) by nra.
    exact (initial_feature_injective m n heq).
  - intros ->.
    unfold kernel_distance.
    ring.
Qed.

Definition nontrivial_cycle (n period : nat) : Prop :=
  (3 <= n)%nat /\ (0 < period)%nat /\ iterate period n = n.

Theorem nontrivial_cycle_iff_kernel_distance_zero :
  forall horizon n period,
    (0 < horizon)%nat ->
    (nontrivial_cycle n period <->
      (3 <= n)%nat /\ (0 < period)%nat /\
      kernel_distance horizon n (iterate period n) = 0).
Proof.
  intros horizon n period hpos.
  unfold nontrivial_cycle.
  rewrite (kernel_distance_zero_iff horizon n (iterate period n) hpos).
  intuition congruence.
Qed.

(** ** Infinite-horizon limit

    Distances only grow with the horizon.  A start [n] and its [p]-th iterate
    have limiting distance 0 exactly when [n] returns to itself. *)
Theorem kernel_distance_monotone_in_horizon :
  forall m n h1 h2,
    (h1 <= h2)%nat -> kernel_distance h1 m n <= kernel_distance h2 m n.
Proof.
  intros m n h1 h2 Hle.
  rewrite !kernel_distance_as_sum_squares.
  induction Hle as [| h2 Hle IH]; [apply Rle_refl |].
  simpl. pose proof (pow2_ge_0
    (harmonic_feature h2 m - harmonic_feature h2 n)). lra.
Qed.

Theorem infinite_horizon_distance_zero_iff :
  forall m n,
    (forall eps, 0 < eps -> exists N, forall h, (N <= h)%nat ->
      Rabs (kernel_distance h m n) < eps) <-> m = n.
Proof.
  intros m n. split.
  - intros Hlim. destruct (Nat.eq_dec m n) as [| Hne]; [assumption | exfalso].
    set (d := (harmonic_feature 0 m - harmonic_feature 0 n) ^ 2).
    assert (Hd : 0 < d).
    { destruct (Rle_lt_or_eq_dec 0 d (pow2_ge_0 _)) as [? | Hz];
        [assumption |].
      exfalso. apply Hne. apply initial_feature_injective.
      unfold d in Hz. nra. }
    destruct (Hlim d Hd) as [N HN].
    pose proof (HN (S N) (Nat.le_succ_diag_r N)) as Hsmall.
    pose proof (kernel_distance_as_sum_squares (S N) m n) as Hss.
    pose proof (feature_distance_initial_bound (S N) m n (Nat.lt_0_succ N)) as Hb.
    fold d in Hb.
    rewrite Hss in Hsmall.
    pose proof (Rle_abs (feature_distance (S N) m n)).
    lra.
  - intros -> eps Heps. exists 0%nat. intros h _.
    unfold kernel_distance. replace (trajectory_kernel h n n +
      trajectory_kernel h n n - 2 * trajectory_kernel h n n) with 0 by ring.
    rewrite Rabs_R0. exact Heps.
Qed.

Theorem nontrivial_cycle_iff_infinite_horizon_distance_zero :
  forall n period,
    nontrivial_cycle n period <->
    (3 <= n)%nat /\ (0 < period)%nat /\
    forall eps, 0 < eps -> exists N, forall h, (N <= h)%nat ->
      Rabs (kernel_distance h n (iterate period n)) < eps.
Proof.
  intros n period. unfold nontrivial_cycle.
  rewrite infinite_horizon_distance_zero_iff.
  intuition congruence.
Qed.

Example trivial_cycle : iterate 2 1 = 1%nat.
Proof. reflexivity. Qed.

Example nonreturning_start :
  kernel_distance 1 3 (iterate 1 3) <> 0.
Proof.
  intro hz.
  apply (kernel_distance_zero_iff 1 3 (iterate 1 3) (Nat.lt_0_succ 0)) in hz.
  discriminate hz.
Qed.

Example empty_horizon_distance : kernel_distance 0 3 5 = 0.
Proof. unfold kernel_distance. simpl. ring. Qed.

End CollatzHarmonic.
