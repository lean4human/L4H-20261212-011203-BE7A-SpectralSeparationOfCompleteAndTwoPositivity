# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can generator spectra distinguish complete positivity from two-positivity?

## Original statement

    In some fixed matrix dimension, is there a spectrum realized by the generator of a two-positive trace-preserving semigroup that no generator of a completely positive trace-preserving semigroup in the same dimension can realize? Equivalently, are the two classes of attainable generator spectra different in some dimension?
    
    If they differ, what form can a distinguishing constraint on the relaxation rates take? Give an explicit constraint on the multiset of rates $\{\!\{-\operatorname{Re}\lambda_j\}\!\}_{j=1}^{d^2}$ that holds for the completely positive class and is violated by a two-positive example in the same dimension, or show that passing to the rates removes the distinction. The shared bound $\Gamma_j\leq \frac{1}{d}\sum_{\ell=1}^{d^2}\Gamma_\ell$ is already known for both classes. The Lean target fixes the existence of a distinction at the level of the complex generator spectra. A positive answer also calls for addressing the question about the form of rate constraints.

## Source or original work

    Frederik vom Ende, Dariusz Chruściński, Gen Kimura, Paolo Muratore-Ginanneschi. Universal Bound on the Eigenvalues of 2-Positive Trace-Preserving Maps. First arXiv version, 2025. Section Three, Outlook, page eleven, the two questions in the first paragraph after the discussion of Equation Seven.

## Definitions and assumptions

    For each positive integer $d$, work with complex-linear endomorphisms $L$ of $M_d(\mathbb C)$. The semigroup consists of the operator exponentials $e^{tL}$ for all real $t\geq 0$. Trace preservation means $\operatorname{tr}(e^{tL}(X))=\operatorname{tr}(X)$ for every $X\in M_d(\mathbb C)$ and every such $t$. For each amplification size $k$, a map $\Phi$ is $k$-positive when $\operatorname{id}_{M_k(\mathbb C)}\otimes\Phi$ sends every positive semidefinite input to a positive semidefinite output. Two-positivity uses $k=2$, and complete positivity requires this for every positive integer $k$. The respective condition must hold for every map in the semigroup. Each generator spectrum consists of its $d^2$ complex eigenvalues counted with algebraic multiplicity.
