(* Title: BRC_Even
   Author: Craig Alan Feinstein
*)

theory BRC_Even
  imports Fishers_Inequality.Fishers_Inequality SumSquares.FourSquares Pell.Pell
begin

section \<open>The Bruck-Ryser-Chowla theorem\<close>

text \<open>
The Bruck-Ryser-Chowla theorem gives necessary arithmetic conditions
for the existence of a symmetric balanced incomplete block design with
parameters v, k, and lambda. If v is even, then k minus lambda is a
perfect square. If v is odd, then a corresponding nontrivial integral
quadratic equation has a solution, with its sign determined by the
residue of v modulo four. The formalization follows the determinant and
rational-elimination proof in D. R. Stinson, Combinatorial Designs:
Constructions and Analysis, Springer, 2004, Chapter 2 (Symmetric BIBDs),
especially Theorems 2.16 and 2.19.  The proof proceeds through the following stages:

\<^enum> \<^bold>\<open>Even order.\<close>
The determinant of the incidence-matrix identity is used to prove that
the difference between the block size and the index is a perfect square.

\<^enum> \<^bold>\<open>The fundamental quadratic identity.\<close>
The incidence-matrix equation is converted into an identity involving
the linear forms determined by the columns of the incidence matrix.

\<^enum> \<^bold>\<open>Four-square change of variables.\<close>
A representation of the block-size difference as a sum of four squares
is used to transform the variables in blocks of four while preserving
the required quadratic identity.

\<^enum> \<^bold>\<open>Rational diagonal elimination.\<close>
Successive rational substitutions eliminate the linear-square terms.
The substitutions preserve the relevant diagonal quadratic form and
retain a nontrivial solution.

\<^enum> \<^bold>\<open>Order congruent to one modulo four.\<close>
The transformed variables produce a nontrivial rational solution of the
required plus-sign equation.

\<^enum> \<^bold>\<open>Order congruent to three modulo four.\<close>
An additional coordinate is introduced, and the same elimination
procedure produces a nontrivial rational solution of the required
minus-sign equation.

\<^enum> \<^bold>\<open>Passage from rational to integer solutions.\<close>
Denominators are cleared to turn each nontrivial rational solution into
a nontrivial integral solution.

\<^enum> \<^bold>\<open>Final odd-order theorem.\<close>
The two congruence classes modulo four are combined into the standard
Bruck-Ryser-Chowla equation.
\<close>

section \<open>Determinants of square matrices\<close>

lemma det_times_transpose_square:
  fixes A :: "'a::comm_ring_1 mat"
  assumes A: "A \<in> carrier_mat n n"
  shows "(det A)^2 = det (A * A\<^sup>T)"
proof -
  have T: "A\<^sup>T \<in> carrier_mat n n"
    using A by simp
  have "det (A * A\<^sup>T) = det A * det A\<^sup>T"
    by (rule det_mult[OF A T])
  also have "... = (det A)^2"
    by (simp add: det_transpose[OF A] power2_eq_square)
  finally show ?thesis by simp
qed

context ordered_sym_bibd
begin

section \<open>The even-order case\<close>

text \<open>
For a symmetric design, the replication number equals the block size.
Combining this with the standard parameter relation gives the identity
needed to simplify the determinant of the incidence-matrix product.  This
section formalizes the determinant argument of Stinson, Theorem 2.16.
\<close>

lemma symmetric_design_parameter_relation:
  "\<k> * (\<k> - 1) = \<Lambda> * (\<v> - 1)"
  using necessary_condition_one rep_value_sym
  by simp

lemma block_size_index_identity:
  "\<k> + \<Lambda> * (\<v> - 1) = \<k>^2"
proof -
  have
    "\<k> + \<Lambda> * (\<v> - 1) =
     \<k> + \<k> * (\<k> - 1)"
    using symmetric_design_parameter_relation
    by simp
  also have
    "... = \<k>^2"
    by (simp add: algebra_simps power2_eq_square)
  finally show ?thesis .
qed

text \<open>
The known determinant formula for a regular pairwise balanced design
now simplifies because the design is symmetric and
@{term "\<k> + \<Lambda> * (\<v> - 1) = \<k>^2"}.
\<close>

lemma symmetric_incidence_determinant_square:
  "(det N)^2 = \<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)"
proof -
  have
    "det (N * N\<^sup>T) =
     (\<r> + \<Lambda> * (\<v> - 1)) * (\<r> - \<Lambda>)^(\<v> - 1)"
    using determinant_inc_mat_square
    by simp
  also have
    "... =
     (\<k> + \<Lambda> * (\<v> - 1)) * (\<k> - \<Lambda>)^(\<v> - 1)"
    using rep_value_sym
    by simp
  also have
    "... = \<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)"
    using block_size_index_identity
    by simp
  finally have
    "det (N * N\<^sup>T) =
     \<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)"
    .
  then show ?thesis
    using det_times_transpose_square[where A=N and n="\<v>"] N_carrier_mat local.symmetric
    by metis
qed

lemma determinant_quotient_square:
  "(det N)^2 / \<k>^2 = (\<k> - \<Lambda>)^(\<v> - 1)"
proof -
  have
    "(det N)^2 =
     \<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)"
    using symmetric_incidence_determinant_square
    by simp
  then have
    "(det N)^2 / \<k>^2 =
     (\<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)) / \<k>^2"
    by (simp add: divide_simps)
  also have
    "... =
     \<k>^2 / \<k>^2 * (\<k> - \<Lambda>)^(\<v> - 1)"
    by (simp add: divide_simps)
  also have
    "... = 1 * (\<k> - \<Lambda>)^(\<v> - 1)"
    using rep_not_zero
    by fastforce
  also have
    "... = (\<k> - \<Lambda>)^(\<v> - 1)"
    by simp
  finally show ?thesis .
qed

lemma determinant_quotient_power:
  "(det N / \<k>)^2 = (\<k> - \<Lambda>)^(\<v> - 1)"
proof -
  have
    "(det N)^2 / \<k>^2 =
     (\<k> - \<Lambda>)^(\<v> - 1)"
    using determinant_quotient_square
    by simp
  then show ?thesis
    by (simp add: power_divide)
qed

lemma sqrt_block_difference_power_rational:
  "(sqrt (\<k> - \<Lambda>))^(\<v> - 1) \<in> \<rat>"
proof -
  have square:
    "(det N / \<k>)^2 = (\<k> - \<Lambda>)^(\<v> - 1)"
    using determinant_quotient_power
    by simp

  have
    "sqrt ((\<k> - \<Lambda>)^(\<v> - 1)) =
     sqrt ((det N / \<k>)^2)"
    using square
    by simp
  also have
    "... = abs (det N / \<k>)"
    by (metis real_sqrt_abs)
  finally have sqrt_eq:
    "sqrt ((\<k> - \<Lambda>)^(\<v> - 1)) =
     abs (det N / \<k>)"
    .

  have power_eq:
    "(sqrt (\<k> - \<Lambda>))^(\<v> - 1) =
     sqrt ((\<k> - \<Lambda>)^(\<v> - 1))"
    by (simp add: real_sqrt_power)

  have power_abs_eq:
    "(sqrt (\<k> - \<Lambda>))^(\<v> - 1) =
     abs (det N / \<k>)"
    using power_eq sqrt_eq
    by simp

  have abs_rational:
    "abs (det N / \<k>) \<in> \<rat>"
    by simp

  show ?thesis
    using power_abs_eq abs_rational
    by simp
qed

lemma block_size_gt_index:
  "\<k> > \<Lambda>"
  using rep_value_sym index_lt_replication
  by auto

text \<open>
When the order is even, @{term "\<v> - 1"} is odd.  The preceding
determinant argument says that an odd power of @{term "sqrt (\<k> - \<Lambda>)"}
is rational.  Since its square is already rational and nonzero, the
square root itself must be rational.
\<close>

lemma bruck_ryser_chowla_even_rat:
  assumes even_v:
    "even \<v>"
  shows
    "sqrt (\<k> - \<Lambda>) \<in> \<rat>"
proof -
  have difference_rational:
    "\<k> - \<Lambda> \<in> \<rat>"
    by simp

  have power_rational:
    "(sqrt (\<k> - \<Lambda>))^(\<v> - 1) \<in> \<rat>"
    using sqrt_block_difference_power_rational
    by blast

  obtain m where v_form:
    "\<v> = 2 * m"
    and m_pos:
    "m > 0"
    using even_v v_non_zero
    by auto

  have exponent:
    "\<v> - 1 = 2 * m - 1"
    using v_form
    by auto

  have odd_power_rational:
    "(sqrt (\<k> - \<Lambda>))^(2 * m - 1) \<in> \<rat>"
    using power_rational exponent
    by auto

  have quotient_rational:
    "(sqrt (\<k> - \<Lambda>))^(2 * m) /
       sqrt (\<k> - \<Lambda>) \<in> \<rat>"
    using odd_power_rational m_pos
      div_by_0 div_less_iff_less_mult mult.commute
      nonzero_mult_div_cancel_left one_div_two_eq_zero
      pos2 power_eq_0_iff power_minus_mult zero_less_diff
    by (metis nat_0_less_mult_iff)

  have quotient_eq:
    "(sqrt (\<k> - \<Lambda>))^(2 * m) /
       sqrt (\<k> - \<Lambda>) =
     (\<k> - \<Lambda>)^m * (1 / sqrt (\<k> - \<Lambda>))"
    using block_size_gt_index
    by (simp add: power_mult)

  have difference_power_rational:
    "(\<k> - \<Lambda>)^m \<in> \<rat>"
    using difference_rational
    by (simp add: power_mult Rats_mult_iff)

  have inverse_rational:
    "1 / sqrt (\<k> - \<Lambda>) \<in> \<rat>"
    using quotient_rational quotient_eq
      difference_power_rational block_size_gt_index Rats_mult_iff
    by force

  show ?thesis
    using inverse_rational
    by (simp add: divide_inverse)
qed

text \<open>
The square root of a natural number is either a natural number or
irrational.  Its rationality therefore implies that it is a natural
number, completing the even-order case.
\<close>

theorem bruck_ryser_chowla_even:
  assumes even_v:
    "even \<v>"
  shows
    "sqrt (\<k> - \<Lambda>) \<in> \<nat>"
proof -
  have
    "sqrt (\<k> - \<Lambda>) \<in> \<rat>"
    using bruck_ryser_chowla_even_rat even_v
    by simp
  then show ?thesis
    using sqrt_nat_or_irrat'
    by blast
qed

end

end
