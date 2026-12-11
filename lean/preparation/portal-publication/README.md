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

## Source attribution

Authors: Paul Erdős

Location: Erdős Problems, problem 692, the final sentence of the main statement, asking where the density achieves its maximum for a fixed lower endpoint.

The catalog attributes the question to Paul Erdős and mentions Oberwolfach in 1986. Stijn Cambie’s paper concerns the adjoining unimodality question.

Previous manuscript commit: `5025dff1f82b33f75ea507091a41d158ca878c9c`

## 中文题名

哪些上端点使厄尔德什的区间单约数密度达到最大？

## 中文题面

固定正整数 $n$。在整数上端点 $m\ge n+2$ 中，确定所有使 $\delta_1(n,m)$ 达到全局最大值的 $m$，包括并列的上端点。

一种精确的作答方式是证明以下有限判定规则。令 $Q(a,b)=\prod_{a<p\le b,\ p\ \mathrm{prime}}(1-1/p)$。取 $a$ 为使 $Q(n,a)<1/(2(n+1))$ 的最小整数 $a>n$，再取 $b$ 为使 $Q(a,b)<1/(2(n+1))$ 的最小整数 $b>a$。证明这两个界都存在，并证明对所有 $m\ge n+2$，下述周期比例等于自然密度。最后证明，$m$ 是全局最大点当且仅当 $n+2\le m\le b$，且它的周期比例不小于每个整数 $j$ 在 $n+2\le j\le b$ 时的周期比例。

## 中文假设

对整数 $m\ge n+2$，记 $\delta_1(n,m)$ 为满足恰有一个正约数 $d$ 落在 $n<d<m$ 的正整数 $k$ 的自然密度，即从 $1$ 到 $X$ 中满足条件的比例在 $X$ 趋于无穷时的极限。令 $L(n,m)$ 为严格介于 $n$ 和 $m$ 之间的整数的最小公倍数。周期比例为
$$R(n,m)=\frac{1}{L(n,m)}\#\bigl\{0\le r<L(n,m):\#\{d\in\mathbb{Z}:n<d<m,\ d\mid r\}=1\bigr\}.$$
