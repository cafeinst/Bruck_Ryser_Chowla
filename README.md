# Bruck–Ryser–Chowla Theorem

**Author:** Craig Alan Feinstein

An Isabelle/HOL formalization of the Bruck–Ryser–Chowla theorem,
which establishes necessary arithmetic conditions for the existence
of symmetric balanced incomplete block designs (BIBDs).

The development has been successfully compiled and machine-checked
in Isabelle/HOL.

## Mathematical statement

Suppose that a symmetric $(v,k,\lambda)$-BIBD exists.

- If $v$ is even, then $k-\lambda$ is a perfect square.
- If $v$ is odd, then the Diophantine equation

$$
x^2=(k-\lambda)y^2+(-1)^{(v-1)/2}\lambda z^2
$$

has a nontrivial integer solution.

The formalization follows the determinant and rational elimination
arguments presented in Theorems 2.16 and 2.19 of Stinson's textbook.

## Organization

The development consists of twelve Isabelle theories.

| Theory | Description |
|---|---|
| BRC_Even | Determinant argument and even-order theorem |
| BRC_Quadratic_Forms | Fundamental quadratic identity |
| BRC_Four_Squares | Four-square transformation |
| BRC_Substitution | Rational linear substitutions |
| BRC_Elimination_Step | Single-step elimination |
| BRC_Elimination | Iterated elimination and terminal equations |
| BRC_Reconstruction | Basis expansion and inverse transformations |
| BRC_Plus_Forms | Reconstruction for order congruent to 1 modulo 4 |
| BRC_Plus | Positive-sign rational solution |
| BRC_Minus_Forms | Reconstruction for order congruent to 3 modulo 4 |
| BRC_Minus | Negative-sign rational solution |
| Bruck_Ryser_Chowla | Clearing denominators and final odd-order theorem |

## Dependencies

This development uses Isabelle/HOL and the following entries from
the Archive of Formal Proofs (AFP):

- Fishers_Inequality
- SumSquares
- Pell

## Building

With AFP registered, run the following command from the repository
directory:

    isabelle build -D . -v

Alternatively, specify the AFP directory explicitly:

    isabelle build -d /path/to/afp/thys -D . -v

## Reference

D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*,
Springer, 2004, Chapter 2, Theorems 2.16 and 2.19.
