# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can standard entanglement-assisted prepare-and-measure with product measurements reach the isotropic steering threshold?

## Original statement

    In the standard entanglement-assisted prepare-and-measure scenario, can product measurements certify the entanglement of an isotropic state at visibilities arbitrarily close to the steering threshold from above?
    
    For each integer $d\ge 2$ let
    $$
    |\phi_d^+\rangle=\frac{1}{\sqrt d}\sum_{i=0}^{d-1}|ii\rangle,\qquad
    \rho_v=v|\phi_d^+\rangle\langle\phi_d^+|+(1-v)\frac{I_{d^2}}{d^2},\quad 0\le v\le 1.
    $$
    The steering benchmark quoted in the paper is
    $$
    t_d=\frac{H_d-1}{d-1},\qquad H_d=\sum_{k=1}^{d}\frac{1}{k}.
    $$
    Is it true that for every such $d$ and every $\varepsilon>0$ there exist a visibility $v\in[0,1]$ with $t_d<v<t_d+\varepsilon$ and a protocol with finitely many settings whose conditional distribution $p(c\mid x,z)$ cannot be simulated with a $d$-dimensional quantum message and shared classical randomness alone? The finite numbers of inputs, settings and outcomes can depend on $d$ and $\varepsilon$.

## Source or original work

    Pharnam Bakhshinezhad, Mohammad Mehboudi, Carles Roch i Carceller, Armin Tavakoli. Scalable entanglement certification via quantum communication. PRX Quantum 5, 020319 (2024). The question appears in the discussion on page 7 of version 2 of the preprint.

## Definitions and assumptions

    Alice and Charlie share $\rho_v$ on systems $A$ and $C$, each of dimension $d$. On input $x$, Alice applies an arbitrary completely positive trace-preserving map $\Lambda_x$ from $A$ to a message system $R$ of dimension $d$ and sends $R$ to Charlie. On input $z$, Charlie measures $R$ and $C$ locally, with finite outcome sets. The measurement on either system may be chosen using the result on the other if it is performed second. When both measurements are independent, their POVMs are simply chosen by $z$. Here each POVM consists of positive semidefinite effects summing to the identity. Charlie applies a stochastic rule $q(c\mid z,a,b)$ to the local results $a$ on $R$ and $b$ on $C$. The rule can use the setting by including it in the local outcome labels.
    
    If $E_{ab\mid z}$ is the tensor product of the two local effects for that pair of outcomes, with the second effect conditioned on the first result in the adaptive case, the observed distribution is
    $$
    p(c\mid x,z)=
    \sum_{a,b}q(c\mid z,a,b)\operatorname{tr}\!\left[
    (\Lambda_x\otimes\operatorname{id}_C)(\rho_v)E_{ab\mid z}
    \right].
    $$
    The simulation model permits arbitrary $d$-dimensional density matrices $\alpha_{x,\lambda}$ and arbitrary POVMs $\{B_{c\mid z,\lambda}\}_c$ on the message. A simulation must satisfy
    $$
    p(c\mid x,z)=\sum_\lambda w_\lambda
    \operatorname{tr}\!\left(\alpha_{x,\lambda}B_{c\mid z,\lambda}\right)
    \quad\text{for all }x,z,c,
    $$
    where the weights of the shared classical variable are nonnegative, sum to one and are independent of both inputs. For finite input and outcome sets a finite mixture suffices, since the fixed-strategy distributions form a compact set in a finite-dimensional real vector space.
