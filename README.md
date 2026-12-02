# KernelCert

`KernelCert` is a small [Coq](https://coq.inria.fr/) project that uses a proof assistant to check, line by line, some mathematical facts about *kernels*. It has four proof tracks: a classical neural tangent kernel, a quantum-circuit version of it, Riemann-style harmonic kernels, and a harmonic kernel along Collatz trajectories.

## Contents

- [Background for non-specialists](#background-for-non-specialists)
  - [What is a machine learning kernel?](#what-is-a-machine-learning-kernel)
  - [What does the formalization give us confidence in?](#what-does-the-formalization-give-us-confidence-in)
  - [Infinite limits: the common thread](#infinite-limits-the-common-thread)
- [The four tracks at a glance](#the-four-tracks-at-a-glance)
- [The shared Gram-form pattern](#the-shared-gram-form-pattern)
- [Neural Tangent Kernel (NTK)](#neural-tangent-kernel-ntk)
  - [What is formalized here?](#what-is-formalized-here)
  - [Theory and practice](#theory-and-practice)
    - [Theory](#theory)
    - [Practice](#practice)
  - [Infinite-width limit](#infinite-width-limit)
  - [File layout](#file-layout)
  - [Build](#build)
- [Quantum Neural Tangent Kernel (QNTK)](#quantum-neural-tangent-kernel-qntk)
  - [Current state](#current-state)
  - [What is formalized here?](#what-is-formalized-here-1)
  - [Infinite-width limit: many qubits](#infinite-width-limit-many-qubits)
  - [File layout](#file-layout-1)
  - [Build](#build-1)
- [Riemann Harmonic Kernels](#riemann-harmonic-kernels)
  - [What is formalized here?](#what-is-formalized-here-2)
  - [Infinite-width limit: infinite cutoff](#infinite-width-limit-infinite-cutoff)
  - [File layout](#file-layout-2)
  - [Build](#build-2)
- [Collatz Harmonic Kernels](#collatz-harmonic-kernels)
  - [What is formalized here?](#what-is-formalized-here-3)
  - [Infinite-width limit: infinite horizon](#infinite-width-limit-infinite-horizon)
  - [File layout](#file-layout-3)
  - [Build](#build-3)
- [License](#license)

## Background for non-specialists

### What is a machine learning kernel?

A *kernel* is a score `K(x, y)` that says how similar two things `x` and `y` are. A learning algorithm can use that score instead of looking at the raw data: if two inputs score as similar, the model treats them alike. Kernels are a classic tool for tasks such as classification and curve fitting.

A kernel is only usable for learning if it behaves like a genuine similarity measure. Two basic properties are needed:

- **Symmetry:** `K(x, y) = K(y, x)`, so similarity does not depend on the order.
- **Positive semidefiniteness:** any weighted combination of scores is never negative. This is what guarantees that the associated learning problems are well-posed.

The *neural tangent kernel* (NTK) connects kernels to neural networks. It measures two inputs as similar when changing the network's internal parameters moves their outputs in similar ways. Very wide networks (many neurons per layer) behave like a fixed kernel during training, so the kernel explains what the network learns. This project also covers a quantum-circuit analogue, and two kernels built from number-theoretic sequences (sums over the integers, and the Collatz `3n+1` trajectories).

### What does the formalization give us confidence in?

Coq checks every theorem here mechanically, so the results do not rest on a pen-and-paper argument or on testing a few examples. Specifically, it raises our confidence that:

- each kernel really is a valid kernel (symmetric and positive semidefinite) for **every** finite input, not just the ones we tried;
- the claimed formulas are exact (for example, the quantum parameter-shift rule, which hardware uses to measure gradients, is proved to be the true derivative);
- the size-dependence statements hold (noise scaling, linear scaling with qubits, and the infinite limits below), with every assumption written out in the theorem statement.

It does **not** show that these kernels make good learners, and it does not prove open conjectures. The Riemann and Collatz tracks are finite-kernel illustrations; they do not prove the Riemann hypothesis or the Collatz conjecture.

### Infinite limits: the common thread

Each track has a "size knob": make it larger and larger and ask whether the kernel settles down to a clean limiting kernel. For neural networks the knob is the layer width, and the limit is the famous infinite-width NTK. Every track now has a theorem of this kind, stated with the same definition (`InfiniteLimit.kernel_converges` in `theories/Kernel/Core.v`):

| Track | Size knob going to infinity | What Coq proves in the limit |
| --- | --- | --- |
| NTK | network width | width-indexed kernels converge to a limiting kernel (`ntk_infinite_width_convergence_from_eventual_feature_stability`) |
| Quantum NTK | number of qubits | the kernel per qubit converges (`uniform_product_qntk_large_system_limit`) |
| Riemann | number of terms in the sum | the finite sums converge, with limit between 1 and 2 (`zeta_dirichlet_kernel_converges`) |
| Collatz | number of trajectory steps | the kernel distance is nondecreasing, and its limit is zero exactly when a cycle returns (`infinite_horizon_distance_zero_iff`) |

## The four tracks at a glance

- **NTK**: a simple finite-feature kernel with an infinite-width convergence theorem and a training-time constancy theorem.
- **Quantum NTK**: a quantum-circuit Jacobian kernel built from an explicit circuit model with an exactly proved parameter-shift rule (symmetric, positive semidefinite, noise scaling, linear qubit scaling, large-qubit limit), alongside the earlier scalar noise/scaling surrogates, which it is bridged to.
- **Riemann Harmonic**: harmonic features, finite Dirichlet sums with an infinite-cutoff limit, and a Gaussian-weighted finite theta kernel with symmetry and nonnegative finite quadratic forms.
- **Collatz Harmonic**: reciprocal features along Collatz trajectories, a positive-semidefinite kernel, an exact kernel-distance characterization of nontrivial cycles, and its infinite-horizon form.

## The shared Gram-form pattern

Every track proves the same fact: a kernel built from features is symmetric and
its finite Gram quadratic form $\sum_{i,j}c_ic_jK(x_i,x_j)$ is nonnegative.
The mathematical use is always one of three steps, and all tracks share
`theories/Kernel/Core.v` for them (together with the shared `InfiniteLimit` definition above):

1. **Rank-one positivity.** For a scalar feature $\phi$ and
   $K(x,y)=\phi(x)\phi(y)$, the form equals $\bigl(\sum_i c_i\phi(x_i)\bigr)^2\ge0$.
2. **Closure.** Sums and nonnegative scalings of positive-semidefinite
   kernels stay positive semidefinite (`psd_add`, `psd_scale`, `psd_zero`).
3. **Decomposition.** A track's kernel is written as a finite sum of rank-one
   kernels, so positivity follows from steps 1 and 2.

| Track | Kernel as a sum of rank-one kernels | Index type |
| --- | --- | --- |
| NTK | $K(x,y)=\sum_{k=1}^{2}J_k(x)J_k(y)$, Jacobian components | $\mathbb R$ |
| Quantum Jacobian | $\sum_{k=0}^{P-1}J_k(x)J_k(y)$, parameter-shift Jacobian components | any type |
| Riemann | $\sum_{r\le N}w_r\,r^{-m}r^{-n}$ | $\mathbb N$ |
| Collatz | $\sum_{j=0}^{N-1}h_j(m)h_j(n)$ | $\mathbb N$ |

`Kernel/Core.v` has two layers: `FiniteKernel` (natural-number indices, used
by Riemann and Collatz) and `GramKernel` (any index type, used by NTK and the
quantum Jacobian kernel). A bridge theorem
(`gram_quadratic_matches_finite_kernel`) shows they agree on `nat`. The NTK
bridges are `kernel_of_as_rank_one_sum`, `kernel_of_gram_psd`, and
`kernel_quadratic_is_gram_quadratic`. The tracks' use-case definitions stay
separate; none depends on another track.

## Neural Tangent Kernel (NTK)

This section isolates the core empirical NTK idea:

> an NTK can be written as a Jacobian-feature inner product.

### What is formalized here?

This Coq project proves a tiny but useful slice of NTK theory:

1. A finite-dimensional feature-map kernel

   ```math
   K_\phi(x, y) = \langle \phi(x), \phi(y) \rangle
   ```

   is symmetric.
2. Its finite Gram quadratic form is nonnegative, i.e. it is positive semidefinite in the standard kernel sense.
3. For a scalar affine network

   ```math
   f_{(w,b)}(x) = wx + b,
   ```

   the parameter-Jacobian feature is

   ```math
   \phi(x) = (x, 1),
   ```

   so the induced NTK is

   ```math
   K(x,y) = xy + 1.
   ```

4. A width-indexed NTK family converges pointwise to a limiting kernel under eventual feature stability (formalized in `pointwise_limit_of_width_kernels`).
5. If the Jacobian feature is parameter-independent, the NTK is constant across training time indices.
6. A polynomial Jacobian-map case study is embedded as an NTK feature source: the map is defined in Coq, the listed four preimages are proved to share the image `(1,0,0)`, and the induced projected NTK inherits symmetry/PSD/convergence/constancy results from the core theory.

This is intentionally small and illustrative. It gives a concrete formal proof of the Jacobian-contraction picture, extends it with an explicit infinite-width convergence layer, and captures a training-time constancy theorem for parameter-independent Jacobians.

### Theory and practice

#### Theory

The NTK of a model is the inner product of output derivatives with respect to parameters. For a scalar-output network `f(θ, x)`, the empirical NTK is

```math
K(x,y) = \left\langle \nabla_\theta f(\theta, x), \nabla_\theta f(\theta, y) \right\rangle.
```

In the infinite-width regime this kernel can become nearly constant during training, which is one of the key reasons NTKs are useful in theory: gradient descent can then be approximated by kernel regression dynamics. This repository includes a formal pointwise convergence theorem for width-indexed NTKs under eventual feature stability assumptions.

#### Practice

In practice, empirical NTKs are often computed by contracting Jacobians. This repository formalizes that core algebraic idea in the smallest setting where the proof is easy to read:

- a 2-dimensional parameter space,
- a scalar affine model,
- an exact closed-form kernel,
- and a proof that every finite Gram quadratic form is nonnegative.

### Infinite-width limit

Here the size knob is the network width. A width-indexed family of Jacobian
features induces a family of kernels; `ntk_infinite_width_convergence_from_eventual_feature_stability`
proves they converge pointwise to the limiting kernel once the features stop
changing with width. `width_limit_is_shared_kernel_limit` shows this is the
shared `InfiniteLimit.kernel_converges` notion used by the other tracks.

### File layout

- `theories/NTK/Core.v`:
  general finite-feature kernel machinery over 2D real features, including:
  - symmetry of `kernel_of`,
  - an explicit Jacobian-feature contraction theorem,
  - a Gram/quadratic-form identity,
  - nonnegativity of the induced quadratic form,
  - a bridge to the shared `GramKernel` layer (the NTK is a sum of two rank-one kernels, so `GramKernel.psd` holds).
- `theories/NTK/Asymptotic.v`:
  asymptotic NTK statements, including:
  - an infinite-width convergence theorem from eventual feature stability,
  - a training-time NTK constancy theorem from parameter-independent Jacobians.
- `theories/NTK/Affine.v`:
  the affine network instance with feature `(x, 1)` and closed-form NTK `xy + 1`, plus concrete instantiations of the convergence and constancy theorems.
- `theories/NTK/JacobianMap.v`:
  a polynomial Jacobian-map case study that:
  - defines `t = 1 + xy`, `q = t^2 z + y^2 (1 + 3t)`, and the 3D polynomial map,
  - proves the four stated points map to `(1,0,0)`,
  - projects map components into a 2D NTK feature and reuses core symmetry/PSD/asymptotic theorems.
- `theories/NTK/Examples.v`:
  tiny sanity-check examples, including a direct demonstration of the Jacobian-feature contraction identity.

### Build

If Coq is installed, build the project from this directory with:

```sh
make ntk
```

To build all Coq targets:

```sh
make all
```

To clean generated Coq artifacts:

```sh
make clean
```


## Quantum Neural Tangent Kernel (QNTK)

This section introduces a compact, assumption-explicit formalization of quantum neural tangent kernel concepts. The structure now mirrors common QNTK literature flow: state primitives (superposition/entanglement), then derived kernel properties (noise robustness and scaling). The large-system scaling lemmas and the large-qubit limit below play the same asymptotic role that infinite-width limits play in the classical NTK track.

The NTK section constructs a kernel from model derivatives. The quantum
track now does the same: `theories/Quantum/JacobianKernel.v` defines a
quantum-circuit Jacobian kernel from parameter-shift gradients, and bridges it
to the earlier scalar surrogates, which are kept unchanged. `theories/Quantum/Circuit.v`
supplies the circuit model and proves the parameter-shift rule exactly.

### Current state

The quantum-circuit Jacobian kernel is defined from circuits, with no assumed
expectation function:

- `Circuit.v` builds the expectation value $f(\theta,x)$ from states, unitary
  gates, an input encoding and a measured observable.
- It proves the **parameter-shift rule exactly**: the shifted difference
  equals the true derivative of $f$ in every parameter.
- `JacobianKernel.v` builds the kernel from those shifts, proves it
  symmetric and positive semidefinite, and derives noise and qubit scaling.
- `JacobianKernel.v` also keeps the earlier scalar noise/scaling surrogates;
  the Jacobian kernel recovers their linear scaling law for the product circuit.

Modeling convention: a complex Hilbert space $\mathbb C^d$ is represented by
its real form $\mathbb R^{2d}$, where Hermitian observables are symmetric
operators and $e^{-itG/2}$ with $G^2=I$ is the rotation
$\cos(t/2)I+\sin(t/2)J$ with $J=-iG$. This is an exact reformulation, not an
approximation. Each trainable parameter drives one gate (shared parameters
need several shifts and are outside this rule). Gates, observables and
encodings are arbitrary, so the results cover every circuit of this form.

### What is formalized here?

**Fault Tolerance (non-vacuous bound)**: for nonnegative ideal signal and error rate in `[0,1]`, the noisy QNTK estimate is proved to stay between `0` and the ideal value.

```math
Q_{\mathrm{noisy}} = Q_{\mathrm{ideal}}(1-\varepsilon),
\qquad 0 \le Q_{\mathrm{noisy}} \le Q_{\mathrm{ideal}}.
```

Here $Q_{\mathrm{ideal}}\ge0$ and $0\le\varepsilon\le1$ are explicit
assumptions of the scalar attenuation model.

**Scalability (linear and monotone)**: the size-indexed QNTK surrogate is linear in system size, monotone under nonnegative per-qubit contribution, and has a one-step increment law.

```math
Q_n = n q,\qquad Q_{n+1}=Q_n+q.
```

Here $n$ is the number of qubits and $q\ge0$ is an assumed per-qubit
contribution, so increasing $n$ cannot decrease the estimate.

**Compositional quantum gains**: superposition and entanglement gains are represented explicitly as abstract nonnegative contributions used in a derived effective QNTK estimate.

```math
Q_{\mathrm{effective}}
= n(q_{\mathrm{base}}+g_{\mathrm{superposition}}+g_{\mathrm{entanglement}})
  (1-\varepsilon)\ge0.
```

The base contribution and both gains are assumed nonnegative, with
$0\le\varepsilon\le1$; the theorem verifies that combining them preserves
nonnegativity, rather than proving a quantum advantage.

**Circuits and the exact parameter-shift rule** (`Circuit.v`). A circuit is a
list of gates, each a fixed isometry or a rotation by a trainable parameter,
applied to an encoded input $|\psi(x)\rangle$ and read out through an observable
$O$:

```math
f(\theta,x)=\langle\psi_\theta(x)|\,O\,|\psi_\theta(x)\rangle .
```

Coq proves the rotation gates are unitary, that $f$ depends on each parameter
as $A+B\cos t+D\sin t$, and from this the exact rule

```math
\frac{\partial f}{\partial\theta_k}
=\tfrac{1}{2}\Bigl(f\bigl(\theta+\tfrac{\pi}{2}e_k,x\bigr)
-f\bigl(\theta-\tfrac{\pi}{2}e_k,x\bigr)\Bigr).
```

**Quantum-circuit Jacobian kernel** (`JacobianKernel.v`). The Jacobian feature
and kernel are

```math
J_k(x)=\tfrac{1}{2}\Bigl(f\bigl(\theta+\tfrac{\pi}{2}e_k,x\bigr)
-f\bigl(\theta-\tfrac{\pi}{2}e_k,x\bigr)\Bigr),
\qquad
\mathrm{QNTK}(x,y)=\sum_{k=0}^{P-1}J_k(x)J_k(y).
```

By the rule above, `circuit_qntk_is_jacobian_kernel` shows this is the inner
product of the true parameter gradients of every circuit's expectation value,
exactly as in the classical NTK. Coq also proves it is symmetric, positive
semidefinite (via the shared `GramKernel` closure rules) and nonnegative on the
diagonal. Attenuating the expectation by $(1-\varepsilon)$ scales the kernel by
exactly $(1-\varepsilon)^2$, and on the diagonal it stays below the scalar
`fault_tolerant_qntk_estimate`.

**Concrete circuits.** For one qubit, encode $x$ with $R_Y(x)$, apply
$R_Y(\theta)$ and measure $Z$. Coq proves this circuit, built from the general
model, has $f(\theta,x)=\cos(\theta+x)$. For the $n$-qubit product circuit
measuring the sum of $Z$ observables, the shift rule is the exact derivative
and

```math
J_k(x)=-\sin(\theta_k+x),\qquad
\mathrm{QNTK}(x,y)=\sum_{k=0}^{n-1}\sin(\theta_k+x)\sin(\theta_k+y).
```

With equal angles this is exactly `scalable_qntk_estimate n q` for
$q=\sin(\theta_0+x)\sin(\theta_0+y)$, so the linear-scaling surrogate is
derived rather than assumed for this circuit.

### Infinite-width limit: many qubits

Here the size knob is the number of qubits $n$ (the quantum counterpart of
width). The raw kernel grows linearly in $n$, so the limit is taken for the
kernel per qubit. For the uniform product circuit,
`uniform_product_qntk_large_system_limit` proves

```math
\frac{\mathrm{QNTK}_n(x,y)}{n}\;\longrightarrow\;
\sin(\theta_0+x)\sin(\theta_0+y)\qquad(n\to\infty),
```

in the shared `InfiniteLimit.kernel_converges` sense. This follows from the
exact identity above, so the normalized kernel is already equal to its limit
for every $n\ge1$.

### File layout

- `theories/Quantum/Circuit.v`:
  states, unitary rotation gates, observables and circuits; the trigonometric form of the expectation value; the exact parameter-shift rule; the kernel-is-gradient-inner-product theorem; and the single-qubit RY instance.
- `theories/Quantum/JacobianKernel.v`:
  parameter-shift Jacobian kernel, its Gram properties, noise scaling, the product-circuit instance, and the assumption-explicit scalar surrogates (noise attenuation, linear size scaling, compositional gains) it bridges to.
- `theories/Quantum/Superposition.v`:
  minimal linear-combination state model used as a superposition-side primitive.
- `theories/Quantum/Entanglement.v`:
  minimal entanglement-side primitives and a nonnegativity result for a size-indexed interaction-strength surrogate.

### Build

If Coq is installed, build the project (including the shared `Kernel/Core.v`) from this directory with:

```sh
make quantum
```


To clean generated Coq artifacts:

```sh
make clean
```

This project remains a pedagogical artifact focused on foundational principles, compiler-style formalization, and basic quantum-kernel reasoning rather than a complete production-grade quantum machine learning stack.

## Riemann Harmonic Kernels

The analytic zeta function begins with the Dirichlet series
$\zeta(s)=\sum_{r\ge1}r^{-s}$ when the real part of $s$ is greater than 1. This Coq
development does not formalize the complex function or its zeros. It
formalizes finite real-valued kernels that illustrate how kernel positivity
can be built and verified step by step.

### What is formalized here?

**Harmonic feature kernel:** the feature $h(n)=1/(n+1)$ induces
$K(m,n)=h(m)h(n)$. Coq proves the feature is positive and non-increasing,
and that the kernel is symmetric with nonnegative finite quadratic forms.

**Finite zeta Dirichlet kernel:** for a natural-number cutoff $N$,

```math
Z_N(m,n)=\sum_{r=1}^{N}r^{-(m+n)}.
```

When $m+n>1$, these partial sums converge to $\zeta(m+n)$; this
development proves facts about each finite sum, not that limit. The kernel
is defined inductively from the empty sum, adding one feature outer
product at each step. Its finite Gram form is a sum of squares,

```math
\sum_{i,j}c_i c_j Z_N(n_i,n_j)
=\sum_{r=1}^{N}\left(\sum_i c_i r^{-n_i}\right)^2\ge0,
```

so Coq proves its symmetry and positive semidefiniteness.

**Finite theta-weighted kernel:**
`theories/Riemann/Theta.v` defines

```math
T_{N,t}(m,n)=\sum_{r=1}^{N}e^{-t r^2}r^{-(m+n)}.
```

Its inductive definition adds one Gaussian-weighted feature outer product
at each step. Since each weight $e^{-t r^2}$ is positive, its finite
Gram form is also a sum of nonnegative weighted squares. Coq proves
symmetry and positive semidefiniteness for every finite cutoff and real
$t$; at $t=0$, it proves $T_{N,0}=Z_N$.

The community project
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
formalizes work originally published by Levent Alpöge. Its full proof uses
arithmetic theta kernels on definite spaces within a much larger argument
that establishes prime-sum bounds and derives the zero-location result. The
Coq development formalizes a simplified kernel-level pattern used in that
broader area: build a theta-weighted kernel inductively from features, then
prove its finite Gram form is nonnegative. These are not the Lean project's
arithmetic theta kernels and are not used by its proof; they provide a small,
machine-checked illustration of one underlying kernel construction.

### Infinite-width limit: infinite cutoff

Here the size knob is the cutoff $N$, the number of terms (features) in the
sum. For $m+n\ge2$, `zeta_dirichlet_kernel_converges` proves that
$Z_N(m,n)$ is nondecreasing in $N$, bounded above by 2, and converges to a
limit $\ell$ with $1\le\ell\le2$. Analytically this limit is
$\zeta(m+n)$; that identification, and the case $m+n<2$ (where the series
diverges), are not formalized.

### File layout

- `theories/Riemann/Zeta.v`:
  harmonic feature kernel and finite zeta Dirichlet kernel, including their
  symmetry and positive-semidefinite results and the infinite-cutoff
  convergence theorem.
- `theories/Riemann/Theta.v`:
  finite theta-weighted Dirichlet kernel, with symmetry and
  positive-semidefinite results and the zero-parameter identity with
  `zeta_dirichlet_kernel`.

### Build

If Coq is installed, build the Riemann kernel target from this directory with:

```sh
make riemann
```

To build all Coq targets:

```sh
make all
```

To clean generated Coq artifacts:

```sh
make clean
```

## Collatz Harmonic Kernels

The Collatz rule repeatedly halves an even number or replaces an odd number
by three times that number plus one. Here we use the shortcut map $T$, which
also halves the odd result in the same step:

```math
T(n)=
\begin{cases}
n/2 & n\text{ even},\\
(3n+1)/2 & n\text{ odd}.
\end{cases}
```

Its familiar positive cycle is $1\to2\to1$. The full Collatz conjecture says
every positive starting value eventually reaches this cycle. This development
instead characterizes possible nontrivial cycles using a harmonic kernel;
it does not prove that they are absent or that every trajectory reaches 1.

### What is formalized here?

**Harmonic trajectory features and kernel.** Write $T^j(n)$ for $j$ repeated
steps, with $T^0(n)=n$. The reciprocal feature and finite trajectory kernel are

```math
h_j(n)=\frac{1}{1+T^j(n)},\qquad
C_N(m,n)=\sum_{j=0}^{N-1}h_j(m)h_j(n).
```

Both iteration and the kernel are defined recursively on natural numbers.
Each new observation adds one feature outer product. Coq proves symmetry and
positive semidefiniteness for every finite horizon $N$. Here "harmonic"
describes the reciprocal feature, not a harmonic-function property of $T$.

**Kernel-based characterization of nontrivial cycles.** The kernel defines
a squared distance between the observed trajectory features:

```math
D_N(m,n)=C_N(m,m)+C_N(n,n)-2C_N(m,n)
=\sum_{j=0}^{N-1}\bigl(h_j(m)-h_j(n)\bigr)^2.
```

Coq proves this sum-of-squares identity and nonnegativity. For every $N\ge1$,
it also proves $D_N(m,n)=0$ exactly when $m=n$: the initial reciprocal feature
already distinguishes every pair of starting values. Consequently, for
$n\ge3$ and a positive proposed period $p$,

```math
D_N(n,T^p(n))=0\quad\Longleftrightarrow\quad T^p(n)=n.
```

The theorem `nontrivial_cycle_iff_kernel_distance_zero` packages this as an
exact characterization of nontrivial cycle witnesses, including the
restrictions on the starting value and period. The period need not be the
smallest one. This is a verified reformulation of cycle detection, not a
method that rules cycles out: zero distance still requires an actual return.
The positive horizon matters; an empty horizon gives zero distance for
every pair of numbers.

### Infinite-width limit: infinite horizon

Here the size knob is the horizon $N$, the number of trajectory steps
observed. `kernel_distance_monotone_in_horizon` proves $D_N(m,n)$ never
decreases as $N$ grows. Its limit is zero exactly when the two starts are
equal (`infinite_horizon_distance_zero_iff`); in particular,
`nontrivial_cycle_iff_infinite_horizon_distance_zero` restates the cycle
characterization as "the limiting distance between $n$ and $T^p(n)$ is
zero". The kernel $C_N$ itself need not converge, because a trajectory that
stays on a cycle keeps adding positive terms; the distance is the
well-behaved quantity.

### File layout

- `theories/Collatz/Harmonic.v`:
  the shortcut Collatz map, recursive trajectories and harmonic kernel,
  symmetry/positive-semidefinite proofs, the squared-distance identity,
  the nontrivial-cycle characterization, and its infinite-horizon limit.

The development reuses the finite Gram-form helpers in
`theories/Kernel/Core.v`.

### Build

If Coq is installed, build the Collatz kernel and its helper dependency with:

```sh
make collatz
```

To build all Coq targets:

```sh
make all
```

To clean generated Coq artifacts:

```sh
make clean
```

## License

This subproject is licensed under the MIT License. See `LICENSE`.
