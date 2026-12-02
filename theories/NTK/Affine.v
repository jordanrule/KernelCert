From Stdlib Require Import Reals List Psatz Ring Lia.
Import ListNotations.

From KernelCert.Kernel Require Import Core.
From KernelCert.NTK Require Import Core Asymptotic.

Local Open Scope R_scope.

(** A scalar affine model [f_(w,b)(x) = w x + b].
    Its parameter-Jacobian feature is [(x, 1)], so the corresponding NTK is
    the inner product [(x, 1) · (y, 1) = xy + 1]. *)

Definition params := vec2.

Definition affine_model (theta : params) (x : R) : R :=
  fst theta * x + snd theta.

Definition affine_jacobian_feature (x : R) : vec2 :=
  (x, 1).

Definition affine_ntk : R -> R -> R :=
  kernel_of affine_jacobian_feature.

Fixpoint weighted_input_sum (xs cs : list R) : R :=
  match xs, cs with
  | x :: xs', c :: cs' => c * x + weighted_input_sum xs' cs'
  | _, _ => 0
  end.

Fixpoint coeff_sum (xs cs : list R) : R :=
  match xs, cs with
  | _ :: xs', c :: cs' => c + coeff_sum xs' cs'
  | _, _ => 0
  end.

Theorem affine_model_as_feature_dot :
  forall theta x,
    affine_model theta x = dot theta (affine_jacobian_feature x).
Proof.
  intros [w b] x.
  unfold affine_model, dot, affine_jacobian_feature. simpl. ring.
Qed.

Theorem affine_ntk_is_jacobian_contraction :
  forall x y,
    affine_ntk x y = dot (affine_jacobian_feature x) (affine_jacobian_feature y).
Proof.
  intros x y.
  unfold affine_ntk.
  apply kernel_of_is_jacobian_feature_contraction.
Qed.

Theorem affine_ntk_closed_form :
  forall x y,
    affine_ntk x y = x * y + 1.
Proof.
  intros x y.
  unfold affine_ntk, kernel_of, dot, affine_jacobian_feature. simpl. ring.
Qed.

Theorem affine_ntk_symmetric :
  forall x y,
    affine_ntk x y = affine_ntk y x.
Proof.
  apply kernel_of_symmetric.
Qed.

Lemma fst_feature_sum_affine :
  forall xs cs,
    fst (feature_sum affine_jacobian_feature xs cs) = weighted_input_sum xs cs.
Proof.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; reflexivity.
  - destruct cs as [| c cs].
    + simpl. reflexivity.
    + simpl. rewrite IH. ring.
Qed.

Theorem snd_feature_sum_affine_closed_form :
  forall xs cs,
    snd (feature_sum affine_jacobian_feature xs cs) = coeff_sum xs cs.
Proof.
  induction xs as [| x xs IH]; intros cs.
  - destruct cs; simpl; reflexivity.
  - destruct cs as [| c cs].
    + simpl. reflexivity.
    + simpl. rewrite IH. ring.
Qed.

Theorem affine_kernel_quadratic_closed_form :
  forall xs cs,
    kernel_quadratic affine_jacobian_feature xs cs =
    (weighted_input_sum xs cs) ^ 2 + (coeff_sum xs cs) ^ 2.
Proof.
  intros xs cs.
  rewrite kernel_quadratic_as_dot.
  unfold dot.
  rewrite fst_feature_sum_affine, snd_feature_sum_affine_closed_form.
  ring.
Qed.

Theorem affine_kernel_quadratic_nonnegative :
  forall xs cs,
    0 <= kernel_quadratic affine_jacobian_feature xs cs.
Proof.
  intros xs cs.
  rewrite affine_kernel_quadratic_closed_form.
  nra.
Qed.

Definition affine_jacobian_map (_ : params) (x : R) : vec2 :=
  affine_jacobian_feature x.

Definition affine_width_features (_ : nat) : R -> vec2 :=
  affine_jacobian_feature.

Theorem affine_ntk_infinite_width_convergence :
  pointwise_limit_of_width_kernels affine_width_features affine_jacobian_feature.
Proof.
  apply ntk_infinite_width_convergence_from_eventual_feature_stability.
  intro x.
  exists 0%nat.
  intros n _.
  reflexivity.
Qed.

Theorem affine_ntk_training_time_constancy :
  forall theta_t t1 t2 x y,
    ntk_trajectory affine_jacobian_map theta_t t1 x y =
    ntk_trajectory affine_jacobian_map theta_t t2 x y.
Proof.
  intros theta_t t1 t2 x y.
  apply ntk_training_time_constancy_from_parameter_independent_jacobian.
  intros theta1 theta2 z.
  reflexivity.
Qed.

(** A width-dependent family whose bias feature is [1 + 1/(n+1)] converges to
    the affine Jacobian feature without ever being equal to it. *)
Definition affine_perturbed_features (n : nat) (x : R) : vec2 :=
  (x, 1 + / INR (S n)).

Theorem affine_perturbed_kernel_closed_form :
  forall n x y,
    width_kernel affine_perturbed_features n x y =
    x * y + (1 + / INR (S n)) ^ 2.
Proof.
  intros n x y.
  unfold width_kernel, kernel_of, dot, affine_perturbed_features. simpl. ring.
Qed.

Lemma inv_succ_converges_to_zero :
  Un_cv (fun n => / INR (S n)) 0.
Proof.
  intros eps Heps.
  destruct (INR_unbounded (/ eps)) as [N HN].
  exists N. intros n Hn.
  unfold R_dist. rewrite Rminus_0_r.
  assert (Hpos : 0 < / INR (S n)).
  { apply Rinv_0_lt_compat. apply lt_0_INR. lia. }
  rewrite Rabs_pos_eq by lra.
  assert (Hle : INR N <= INR n) by (apply le_INR; exact Hn).
  assert (Hlt : / eps < INR (S n)) by (rewrite S_INR; lra).
  assert (Hinv : 0 < / eps) by (apply Rinv_0_lt_compat; exact Heps).
  pose proof (Rinv_lt_contravar (/ eps) (INR (S n))
    (Rmult_lt_0_compat _ _ Hinv (Rlt_trans _ _ _ Hinv Hlt)) Hlt) as H.
  rewrite Rinv_inv in H. exact H.
Qed.

Theorem affine_perturbed_ntk_infinite_width_convergence :
  InfiniteLimit.kernel_converges
    (width_kernel affine_perturbed_features) (kernel_of affine_jacobian_feature).
Proof.
  apply ntk_infinite_width_convergence_from_feature_convergence.
  - intro x. unfold affine_perturbed_features. cbn [fst snd].
    intros eps Heps. exists 0%nat. intros n _.
    unfold R_dist. rewrite Rminus_diag_eq by reflexivity.
    rewrite Rabs_R0. exact Heps.
  - intro x. unfold affine_perturbed_features, affine_jacobian_feature. cbn [fst snd].
    intros eps Heps.
    destruct (inv_succ_converges_to_zero eps Heps) as [N HN].
    exists N. intros n Hn.
    specialize (HN n Hn). unfold R_dist in *.
    replace (1 + / INR (S n) - 1) with (/ INR (S n) - 0) by ring.
    exact HN.
Qed.
