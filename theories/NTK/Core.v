From Stdlib Require Import Reals List Psatz Ring FunctionalExtensionality.
Import ListNotations.

From KernelCert.Kernel Require Import Core Jacobian.

Local Open Scope R_scope.

(** A tiny finite-dimensional kernel model suitable for a demonstrative
    Neural Tangent Kernel proof. We model the NTK as a Jacobian-feature inner
    product via explicit Jacobian contraction. *)

Definition vec2 := (R * R)%type.

Definition vzero : vec2 := (0, 0).

Definition vadd (u v : vec2) : vec2 :=
  (fst u + fst v, snd u + snd v).

Definition smul (a : R) (u : vec2) : vec2 :=
  (a * fst u, a * snd u).

Definition dot (u v : vec2) : R :=
  fst u * fst v + snd u * snd v.

Definition kernel_of (phi : R -> vec2) (x y : R) : R :=
  dot (phi x) (phi y).

Theorem kernel_of_is_jacobian_feature_contraction :
  forall phi x y,
    kernel_of phi x y = dot (phi x) (phi y).
Proof.
  intros phi x y.
  unfold kernel_of.
  reflexivity.
Qed.

Fixpoint feature_sum (phi : R -> vec2) (xs cs : list R) : vec2 :=
  match xs, cs with
  | x :: xs', c :: cs' => vadd (smul c (phi x)) (feature_sum phi xs' cs')
  | _, _ => vzero
  end.

Fixpoint kernel_row_sum
    (phi : R -> vec2) (x : R) (ys ds : list R) : R :=
  match ys, ds with
  | y :: ys', d :: ds' => d * kernel_of phi x y + kernel_row_sum phi x ys' ds'
  | _, _ => 0
  end.

Fixpoint kernel_cross_quadratic
    (phi : R -> vec2) (ys ds xs cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' =>
      c * kernel_row_sum phi x ys ds +
      kernel_cross_quadratic phi ys ds xs' cs'
  | _, _ => 0
  end.

Definition kernel_quadratic (phi : R -> vec2) (xs cs : list R) : R :=
  kernel_cross_quadratic phi xs cs xs cs.

Lemma dot_comm : forall u v, dot u v = dot v u.
Proof.
  intros [ux uy] [vx vy].
  unfold dot. simpl. ring.
Qed.

Lemma dot_vzero_l : forall u, dot vzero u = 0.
Proof.
  intros [ux uy].
  unfold dot, vzero. simpl. ring.
Qed.

Lemma dot_vzero_r : forall u, dot u vzero = 0.
Proof.
  intros [ux uy].
  unfold dot, vzero. simpl. ring.
Qed.

Lemma dot_vadd_l : forall u v w, dot (vadd u v) w = dot u w + dot v w.
Proof.
  intros [ux uy] [vx vy] [wx wy].
  unfold dot, vadd. simpl. ring.
Qed.

Lemma dot_vadd_r : forall u v w, dot u (vadd v w) = dot u v + dot u w.
Proof.
  intros [ux uy] [vx vy] [wx wy].
  unfold dot, vadd. simpl. ring.
Qed.

Lemma dot_smul_l : forall a u v, dot (smul a u) v = a * dot u v.
Proof.
  intros a [ux uy] [vx vy].
  unfold dot, smul. simpl. ring.
Qed.

Lemma dot_smul_r : forall a u v, dot u (smul a v) = a * dot u v.
Proof.
  intros a [ux uy] [vx vy].
  unfold dot, smul. simpl. ring.
Qed.

Lemma dot_self_nonnegative : forall u, 0 <= dot u u.
Proof.
  intros [ux uy].
  unfold dot. simpl. nra.
Qed.

Theorem kernel_of_symmetric :
  forall phi x y,
    kernel_of phi x y = kernel_of phi y x.
Proof.
  intros phi x y.
  unfold kernel_of.
  apply dot_comm.
Qed.

Theorem kernel_row_sum_as_dot :
  forall phi x ys ds,
    kernel_row_sum phi x ys ds =
    dot (phi x) (feature_sum phi ys ds).
Proof.
  intros phi x ys.
  induction ys as [| y ys IH]; intros ds.
  - destruct ds; simpl; rewrite dot_vzero_r; ring.
  - destruct ds as [| d ds].
    + simpl. rewrite dot_vzero_r. ring.
    + simpl. rewrite IH. unfold kernel_of.
      rewrite dot_vadd_r, dot_smul_r. ring.
Qed.

Theorem kernel_cross_quadratic_as_dot :
  forall phi ys ds xs cs,
    kernel_cross_quadratic phi ys ds xs cs =
    dot (feature_sum phi xs cs) (feature_sum phi ys ds).
Proof.
  intros phi ys ds xs.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; rewrite dot_vzero_l; ring.
  - destruct cs as [| c cs].
    + simpl. rewrite dot_vzero_l. ring.
    + simpl. rewrite IH, kernel_row_sum_as_dot.
      rewrite dot_vadd_l, dot_smul_l. ring.
Qed.

Theorem kernel_quadratic_as_dot :
  forall phi xs cs,
    kernel_quadratic phi xs cs =
    dot (feature_sum phi xs cs) (feature_sum phi xs cs).
Proof.
  intros phi xs cs.
  unfold kernel_quadratic.
  apply kernel_cross_quadratic_as_dot.
Qed.

Theorem kernel_quadratic_nonnegative :
  forall phi xs cs,
    0 <= kernel_quadratic phi xs cs.
Proof.
  intros phi xs cs.
  rewrite kernel_quadratic_as_dot.
  apply dot_self_nonnegative.
Qed.

(** Bridge to the shared Gram layer in [Kernel/Core.v]: the 2D dot-product
    kernel is a sum of two rank-one feature kernels (one per Jacobian
    component), so its PSD-ness also follows from the shared closure rules. *)

Definition component1 (phi : R -> vec2) (x : R) : R := fst (phi x).
Definition component2 (phi : R -> vec2) (x : R) : R := snd (phi x).

Theorem kernel_of_as_rank_one_sum :
  forall phi x y,
    kernel_of phi x y =
    GramKernel.rank_one (component1 phi) x y +
    GramKernel.rank_one (component2 phi) x y.
Proof.
  intros phi x y.
  unfold kernel_of, dot, GramKernel.rank_one, component1, component2.
  ring.
Qed.

(** The 2D NTK is the shared Jacobian kernel of its two feature components. *)
Definition components (phi : R -> vec2) (k : nat) (x : R) : R :=
  match k with
  | O => fst (phi x)
  | _ => snd (phi x)
  end.

Theorem kernel_of_is_jacobian_kernel :
  forall phi x y,
    kernel_of phi x y = Jacobian.jacobian_kernel (components phi) 2 x y.
Proof.
  intros phi x y.
  unfold kernel_of, dot, components. cbn [Jacobian.jacobian_kernel].
  ring.
Qed.

Theorem kernel_of_gram_psd :
  forall phi, GramKernel.psd (kernel_of phi).
Proof.
  intros phi xs cs.
  assert (H : GramKernel.gram_quadratic (kernel_of phi) xs cs =
    GramKernel.gram_quadratic
      (fun m n => GramKernel.rank_one (component1 phi) m n +
                  GramKernel.rank_one (component2 phi) m n) xs cs).
  { unfold GramKernel.gram_quadratic.
    assert (Hk : kernel_of phi =
      (fun m n => GramKernel.rank_one (component1 phi) m n +
                  GramKernel.rank_one (component2 phi) m n)).
    { apply functional_extensionality; intro m.
      apply functional_extensionality; intro n.
      apply kernel_of_as_rank_one_sum. }
    rewrite Hk. reflexivity. }
  rewrite H.
  apply (GramKernel.psd_add R
    (GramKernel.rank_one (component1 phi))
    (GramKernel.rank_one (component2 phi))
    (GramKernel.psd_rank_one R (component1 phi))
    (GramKernel.psd_rank_one R (component2 phi))).
Qed.

Theorem kernel_quadratic_is_gram_quadratic :
  forall phi xs cs,
    kernel_quadratic phi xs cs =
    GramKernel.gram_quadratic (kernel_of phi) xs cs.
Proof.
  intros phi xs cs.
  unfold kernel_quadratic, GramKernel.gram_quadratic.
  assert (Hrow : forall x ys ds,
    kernel_row_sum phi x ys ds = GramKernel.gram_row (kernel_of phi) x ys ds).
  { intros x ys.
    induction ys as [| y ys IH]; intros ds.
    - destruct ds; reflexivity.
    - destruct ds as [| d ds]; [reflexivity |].
      simpl. rewrite IH. reflexivity. }
  assert (Hcross : forall ys ds xs cs,
    kernel_cross_quadratic phi ys ds xs cs =
    GramKernel.gram_cross (kernel_of phi) ys ds xs cs).
  { intros ys ds xs'.
    induction xs' as [| x xs' IH]; intros cs'.
    - destruct cs'; reflexivity.
    - destruct cs' as [| c cs']; [reflexivity |].
      simpl. rewrite Hrow, IH. reflexivity. }
  apply Hcross.
Qed.
