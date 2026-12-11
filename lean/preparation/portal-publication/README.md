# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which upper endpoints maximize Erdős’s one-divisor interval density?

## Original statement

    Fix a positive integer $n$. Among integer upper endpoints $m\ge n+2$, determine all $m$ where $\delta_1(n,m)$ attains its global maximum, including ties.
    
    One precise form of answer is the following finite rule. Let $Q(a,b)=\prod_{a<p\le b,\ p\ \mathrm{prime}}(1-1/p)$. Take $a$ to be the least integer greater than $n$ with $Q(n,a)<1/(2(n+1))$, and $b$ the least integer greater than $a$ with $Q(a,b)<1/(2(n+1))$. Prove that both cutoffs exist and that the period counts below give the exact density for every $m\ge n+2$. Then prove that $m$ is a global maximizer exactly when $n+2\le m\le b$ and its period proportion is at least as large as that of every integer $j$ with $n+2\le j\le b$.

## Source or original work

    Paul Erdős, as recorded by T. F. Bloom in Erdős Problems, problem 692, the second question in the main statement.

## Definitions and assumptions

    For an integer $m\ge n+2$, let $\delta_1(n,m)$ be the natural density of positive integers $k$ with exactly one positive divisor $d$ satisfying $n<d<m$. Natural density is the limiting proportion among the integers from $1$ to $X$ as $X$ tends to infinity. Let $L(n,m)$ be the least common multiple of the integers strictly between $n$ and $m$. The period proportion is
    $$R(n,m)=\frac{1}{L(n,m)}\#\bigl\{0\le r<L(n,m):\#\{d\in\mathbb{Z}:n<d<m,\ d\mid r\}=1\bigr\}.$$
    The Lean target also includes the lower endpoint zero, whose unique maximizing upper endpoint is two.
