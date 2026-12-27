# Bruck–Ryser–Chowla revision draft

This source distribution has not been compiled. Use a matching Isabelle and AFP release. From this directory, with AFP already registered, run

    isabelle build -D . -v

If AFP is not registered, run

    isabelle build -d /path/to/afp/thys -D . -v

The ROOT file is for local proof checking with document generation disabled. Retain the submission's AFP metadata and document files separately. The uploaded source contained only the theory. Rebuild the submission with its document settings before resubmitting.

## Review guide

- BRC_Even opens with the overview and references Stinson's Theorems 2.16 and 2.19. The square determinant identity uses det_mult and det_transpose outside the design locale.
- BRC_Quadratic_Forms evaluates scaled all-ones and identity matrices for arbitrary natural dimensions and coefficients. Coordinates use AFP vectors throughout, including BRC_Four_Squares and both reconstruction cases.
- BRC_Substitution, BRC_Elimination_Step and BRC_Elimination develop the rational argument independently of the design theories.
- BRC_Reconstruction handles common basis and inverse-block calculations. The inverse-block lemmas are outside the design locale.
- BRC_Plus_Forms and BRC_Minus_Forms introduce the case-specific coefficients, weights and diagonal entries as abbreviations. Eight evaluation lemmas and two unused sum lemmas were removed. BRC_Plus and BRC_Minus prove the respective rational conclusions.
- Bruck_Ryser_Chowla imports both branches and clears denominators. The main even and odd theorem statements are unchanged.

## Checks remaining

Run the session build, paying particular attention to simplification of vector indexing, expanded abbreviations, and the generalized matrix proofs. The static checks cover import reachability, file sizes, local declaration references and the two theorem statements. They do not establish proof correctness.
