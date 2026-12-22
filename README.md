# Formalizing Cheeger's Inequality for Simple Graphs in Lean

This repository contains a formalization of the proof of Cheeger's inequality as described in https://math.pku.edu.cn/teachers/yaoy/Fall2011/cheeger_chung.pdf, section 3.

The Cheeger-constant of a graph $G$ on vertices $V$ is defined as

$$
h_G = \min_{S \subseteq V} \frac{|\partial S|}{\min(|S|, |V \setminus S|)}.
$$

It measures how hard it is to separate the graph into two large pieces while cutting as few edges as possible. The smaller the Cheeger-constant, the better such a separation can be achieved.

Cheeger's inequality relates the Cheeger-constant to the spectral gap $\lambda_2$ of the graph, which is the second smallest eigenvalue of the Laplacian matrix of the graph. Specifically, it states that

$$
\frac{\lambda_2}{2} \leq h_G \leq \sqrt{2\lambda_2}.
$$

Since mathlib does not yet contain a formalization of the Courant-Fischer theorem, we define the spectral gap $\lambda_2$ directly as

$$
\lambda_2 :=
\inf_{\substack{x : V \to \mathbb{R},\ x \neq 0 \\
                   \sum_{v \in V} x(v)d(v) = 0}}
\frac{\sum_{u \sim v} (x(u)-x(v))^2}
       {2\sum_{v \in V} x(v)^2 d(v)}.
$$

and prove that the quantity inside the infimum equals $x^T L x / (2 x^T D x)$, where $L$ is the Laplacian matrix and $D$ is the diagonal degree matrix of the graph.