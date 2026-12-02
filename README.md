# KernelCert

`KernelCert` is a small [Coq](https://coq.inria.fr/) project that formalizes
the mathematics behind the **neural tangent kernel (NTK)** and its quantum
counterpart (QNTK). The goal is to show, with machine-checked proofs, *why*
very wide neural networks behave like kernel methods, and which steps of that
argument are purely algebraic.

The code is organized around one idea:

> A network's tangent kernel is the Gram matrix of its parameter Jacobian,
> and "infinite width" is a limit statement about that Jacobian.

| Directory | Contents |
| --- | --- |
| `theories/Kernel` | Shared material: positive semidefinite kernels, parameter Jacobians, the Jacobian kernel, and infinite-size limits. |
| `theories/NTK` | The classical NTK as an instance of the shared Jacobian kernel. |
| `theories/Quantum` | Quantum circuits, the exact parameter-shift rule, and the QNTK as another instance of the same Jacobian kernel. |

## Why the NTK matters

Training a neural network $f(\theta,x)$ by gradient descent on parameters
$\theta$ is a nonlinear, non-convex problem. The NTK explains why, for very
wide networks, it behaves like something much simpler.

To first order, a small parameter change $\delta$ changes the output by
$f(\theta+\delta,x)\approx f(\theta,x)+\langle\nabla_\theta f(\theta,x),\delta\rangle$.
Gradient descent therefore moves the outputs at two inputs $x,y$ in a way that
is governed by the **tangent kernel**

```math
K_\theta(x,y)=\bigl\langle \nabla_\theta f(\theta,x),\,\nabla_\theta f(\theta,y)\bigr\rangle
=\sum_{k} J_k(x)\,J_k(y),\qquad J_k(x)=\frac{\partial f}{\partial\theta_k}(\theta,x).
```

In general $K_\theta$ changes as training proceeds. The key empirical and
theoretical fact is that as the **width** (neurons per layer) tends to
infinity, two things happen:

1. **Convergence.** With the right parameterization, $K_\theta$ at
   initialization converges to a deterministic limit $K_\infty$.
2. **Constancy.** During training the kernel stops moving, so the network
   evolves like kernel regression with the fixed kernel $K_\infty$: a convex
   problem with closed-form dynamics.

This is the "lazy" or linearized regime. It gives convergence guarantees for
training and a bridge between deep learning and classical kernel theory. It is
also an idealization: real networks of finite width keep learning features
that the NTK regime freezes.

## What a quantum NTK is

A parametrized quantum circuit prepares a state from input $x$ and parameters
$\theta$ and measures an observable $O$, giving an expectation value
$f(\theta,x)=\langle\psi_\theta(x)|O|\psi_\theta(x)\rangle$. This is a model
with trainable parameters, so it has a Jacobian and a tangent kernel exactly as
above. Hardware cannot differentiate $f$, so gradients are measured with the
**parameter-shift rule**, which evaluates $f$ at two shifted parameter values.
The QNTK is the tangent kernel built from those shifted evaluations. Here the
analogue of "width" is the number of qubits.

## Properties of kernels (`theories/Kernel/Core.v`)

A function $K(x,y)$ is a valid kernel when it is symmetric and **positive
semidefinite** (PSD): for all inputs $x_1,\dots,x_m$ and real coefficients
$c_1,\dots,c_m$,

```math
\sum_{i,j} c_i c_j\,K(x_i,x_j)\;\ge\;0 .
```

PSD is what makes kernel regression a well-posed convex problem. The file
proves the three facts from which every kernel in this project is assembled:

- **Rank-one kernels are PSD** (`psd_rank_one`). For $K(x,y)=\phi(x)\phi(y)$
  the form equals $\bigl(\sum_i c_i\phi(x_i)\bigr)^2\ge0$.
- **Closure under sums and nonnegative scalings** (`psd_add`, `psd_scale`,
  `psd_zero`).
- **Infinite-size limits** (`InfiniteLimit.kernel_converges`): a family
  $K_n$ indexed by width or qubit count converges to $K$ when
  $K_n(x,y)\to K(x,y)$ for every pair of inputs.
  `eventually_constant_converges` handles the case where $K_n=K$ for large $n$.

## The Jacobian and the Jacobian kernel (`theories/Kernel/Jacobian.v`)

Everything shared between the classical and quantum tracks lives here. The
file has four parts.

**1. Parameter Jacobians.** A model is a function `f : params -> X -> R`, with
`params = nat -> R`. `is_jacobian f J` says `J theta k x` is the partial
derivative of `f theta x` in parameter $k$ (using Coq's real derivative
`derivable_pt_lim` on `t ↦ f (setp theta k t) x`). Proven properties:

- `jacobian_unique`: the Jacobian is unique.
- `jacobian_scale`, `jacobian_add`: the Jacobian is linear in the model, so
  scaling the output by $c$ (for example noise attenuation) scales $J$ by $c$.

**2. The Jacobian kernel.** `jacobian_kernel J P x y` is
$\sum_{k<P}J_k(x)J_k(y)$. Proven properties:

| Theorem | Statement |
| --- | --- |
| `jacobian_kernel_symmetric` | $K(x,y)=K(y,x)$ |
| `jacobian_kernel_psd` | $K$ is PSD (sum of rank-one kernels) |
| `jacobian_kernel_diagonal_nonnegative` | $K(x,x)\ge0$ |
| `jacobian_kernel_cauchy_schwarz` | $K(x,y)^2\le K(x,x)\,K(y,y)$ |
| `jacobian_kernel_scale` | scaling every $J_k$ by $c$ scales $K$ by $c^2$ |
| `jacobian_kernel_split` | $K$ over $P+Q$ parameters is the sum of the kernels of the two blocks |

The last row is the structural reason width limits work: a wide layer's kernel
is a sum of per-neuron contributions.

**3. Training-time constancy.** `tangent_kernel Jac P theta` is the kernel at
parameters `theta`. `tangent_kernel_constant_along_training` proves that if the
Jacobian does not depend on the parameters, the kernel is identical at every
step of any training trajectory. The main example is a model linear in its
parameters, $f=\sum_k\theta_k\phi_k(x)$: `linear_model_jacobian` proves its
Jacobian is $\phi_k$, hence `linear_model_kernel_constant`. This is the
idealized lazy regime.

**4. Infinite-size limits.** Two proof techniques are formalized.

- *Feature convergence* (`jacobian_kernel_converges`). If each Jacobian
  feature $J^{(n)}_k(x)\to J_k(x)$ as the size $n\to\infty$, then
  $K^{(n)}(x,y)\to K(x,y)$. The proof is an induction on the number of
  parameters using that limits commute with sums and products
  (`CV_plus`, `CV_mult`).
- *Averaging over neurons* (`mean_kernel`, `cesaro_mean`,
  `mean_kernel_converges`). In NTK parameterization the width-$n$ kernel is a
  mean $\frac1n\sum_{k<n}g_k(x)g_k(y)$ over neurons. If the per-neuron
  contributions converge, the mean converges to the same limit. This is
  Cesàro's theorem, proved from first principles with an
  $\varepsilon/2$ argument that splits the sum into a bounded head and a small
  tail. `mean_kernel_identical_neurons` shows that when all neurons are
  identical the mean is exactly width-independent. This is a deterministic
  stand-in for the law of large numbers that drives the random-initialization
  NTK limit; the probabilistic version is not formalized.

## The classical NTK (`theories/NTK`)

The NTK track works in the smallest setting where every proof can be read:
two parameters, scalar inputs.

- `Core.v` defines `kernel_of phi x y`, the inner product of 2D Jacobian
  features, and proves it symmetric and PSD. `kernel_of_is_jacobian_kernel`
  identifies it with the shared `jacobian_kernel` over its two components, so
  everything in `Kernel/Jacobian.v` applies.
- `Affine.v` is the model $f_{(w,b)}(x)=wx+b$. Its Jacobian is
  $(x,1)$ and `affine_ntk_closed_form` gives $K(x,y)=xy+1$.
- `Asymptotic.v` states the infinite-width theorems:
  - `ntk_infinite_width_convergence_from_eventual_feature_stability`: if each
    feature stops changing past some width, the kernels converge.
  - `ntk_infinite_width_convergence_from_feature_convergence`: the more
    general version where features only converge (a corollary of
    `jacobian_kernel_converges`).
  - `ntk_training_time_constancy_from_parameter_independent_jacobian`: the
    kernel is constant in training time (a corollary of
    `tangent_kernel_constant_along_training`).
- `Affine.v` also gives a width-indexed family with bias feature
  $1+\tfrac1{n+1}$ (`affine_perturbed_ntk_infinite_width_convergence`). It is
  never exactly equal to its limit, so it exercises the convergence theorem
  rather than the eventual-stability one. Its kernel is
  $xy+(1+\tfrac1{n+1})^2\to xy+1$.
- `JacobianMap.v` embeds a polynomial map $\mathbb R^3\to\mathbb R^3$ as a
  feature source and reuses the core symmetry, PSD and asymptotic results.
- `Examples.v` contains small sanity checks.

## The quantum NTK (`theories/Quantum`)

- `Circuit.v` builds $f(\theta,x)$ from states, unitary gates, an input
  encoding and an observable. A complex Hilbert space $\mathbb C^d$ is
  modeled by its real form $\mathbb R^{2d}$, which is an exact
  reformulation. Each parameter drives one rotation gate. The file proves
  that $f$ depends on each parameter as $A+B\cos t+D\sin t$ and from this the
  **exact parameter-shift rule**

  ```math
  \frac{\partial f}{\partial\theta_k}
  =\tfrac12\Bigl(f\bigl(\theta+\tfrac\pi2 e_k,x\bigr)-f\bigl(\theta-\tfrac\pi2 e_k,x\bigr)\Bigr).
  ```

  `circuit_shift_is_jacobian` states this as `Jacobian.is_jacobian`, so the
  shift features are the true Jacobian of every circuit of this form.
- `JacobianKernel.v` defines `qntk` as the shared `jacobian_kernel` of the
  shift features. Symmetry, positive semidefiniteness and nonnegativity on the
  diagonal are instances of the shared theorems, and `noisy_qntk_scaling`
  (attenuating the output by $1-\varepsilon$ scales the kernel by
  $(1-\varepsilon)^2$) is an instance of `jacobian_kernel_scale`.
- **Large-qubit limit.** For the uniform $n$-qubit product circuit,
  `uniform_product_qntk_is_scalable_estimate` shows the kernel is exactly
  $n\,\sin(\theta_0+x)\sin(\theta_0+y)$, and
  `uniform_product_qntk_large_system_limit` shows the kernel per qubit
  converges as $n\to\infty$, in the same `kernel_converges` sense as the
  classical width limit.
- The file also keeps scalar surrogates for noise, linear qubit scaling and
  compositional gains (`fault_tolerant_qntk_estimate`,
  `scalable_qntk_estimate`, `effective_qntk_estimate`). These are
  assumption-explicit models, and the product-circuit theorem above connects
  the scaling surrogate to a real circuit. `Superposition.v` and
  `Entanglement.v` are minimal state primitives for them.

## Scope and limitations

- The formalization is exact about finite algebra and real analysis (kernels,
  Jacobians, parameter-shift derivatives, convergence of real sequences).
- It does **not** formalize random initialization, deep architectures, or the
  concentration argument that makes the NTK deterministic at infinite width.
  Width limits are proved from convergence or averaging assumptions on the
  Jacobian features, which are the deterministic core of that argument.
- It does not claim that kernels make good learners or that quantum models
  have an advantage.

## Build

Coq (with the Stdlib reals library) is required.

```sh
make kernel   # Kernel/Core.v and Kernel/Jacobian.v
make ntk      # shared kernel files plus the NTK track
make quantum  # shared kernel files plus the quantum track
make all      # everything
make clean    # remove generated Coq artifacts
```

## License

MIT. See `LICENSE`.
