(* Title: BRC_Minus
   Author: Craig Alan Feinstein
*)

theory BRC_Minus
  imports BRC_Minus_Forms
begin

section \<open>The auxiliary coordinate and the negative sign\<close>

context ordered_sym_bibd
begin

definition brc_extended_vector_from_y_minus ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow> rat vec" where
  "brc_extended_vector_from_y_minus a b c d w y =
     vec (\<v> + 1)
       (\<lambda>i.
          brc_inverse_y_block
            a b c d y
            (i div 4) (i mod 4))"

lemma brc_extended_vector_minus_block:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes h_lt:
    "h < w"
  assumes j_lt:
    "j < 4"
  shows
    "brc_extended_vector_from_y_minus
       a b c d w y $ (4*h+j)
     =
     brc_inverse_y_block a b c d y h j"
proof -
  have index_lt:
    "4*h+j < \<v> + 1"
    using v_form w_pos h_lt j_lt
    by simp

  have div:
    "(4*h+j) div 4 = h"
    using j_lt
    by simp

  have mod:
    "(4*h+j) mod 4 = j"
    using j_lt
    by simp

  show ?thesis
    unfolding brc_extended_vector_from_y_minus_def
    using index_lt div mod
    by simp
qed

lemma brc_extended_vector_minus_block_sqsum:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes h_lt:
    "h < w"
  assumes nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_block_sqsum a b c d
       (brc_extended_vector_from_y_minus
         a b c d w y) h
     =
     (y (4*h))^2 +
     (y (4*h+1))^2 +
     (y (4*h+2))^2 +
     (y (4*h+3))^2"
proof -
  let ?X =
    "brc_extended_vector_from_y_minus
      a b c d w y"

  have x0:
    "?X $ (4*h)
     =
     brc_inverse_y_block a b c d y h 0"
    using brc_extended_vector_minus_block[
      where w = w and h = h and j = 0
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form w_pos h_lt]
    by simp

  have x1:
    "?X $ (4*h+1)
     =
     brc_inverse_y_block a b c d y h 1"
    using brc_extended_vector_minus_block[
      where w = w and h = h and j = 1
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form w_pos h_lt]
    by simp

  have x2:
    "?X $ (4*h+2)
     =
     brc_inverse_y_block a b c d y h 2"
    using brc_extended_vector_minus_block[
      where w = w and h = h and j = 2
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form w_pos h_lt]
    by simp

  have x3:
    "?X $ (4*h+3)
     =
     brc_inverse_y_block a b c d y h 3"
    using brc_extended_vector_minus_block[
      where w = w and h = h and j = 3
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form w_pos h_lt]
    by simp

  have forward:
    "y_of
      ((a,b,c,d),
       (?X $ (4*h),
        ?X $ (4*h+1),
        ?X $ (4*h+2),
        ?X $ (4*h+3)))
     =
     (y (4*h), y (4*h+1),
      y (4*h+2), y (4*h+3))"
    using brc_inverse_y_block_forward[
      where a = a and b = b and c = c and d = d
        and y = y and h = h,
      OF nz]
      x0 x1 x2 x3
    by simp

  show ?thesis
    unfolding y_block_sqsum_def
    using forward
    by simp
qed

lemma brc_extended_vector_minus_eq_extend:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes i_bound:
    "i < \<v> + 1"
  shows
    "brc_extended_vector_from_y_minus
       a b c d w y $ (i)
     =
     brc_extend_x
       (brc_x_from_y_minus a b c d w y)
       (brc_xv1_from_y_minus a b c d w y)
       $ (i)"
proof (cases "i < \<v>")
  case True

  have left:
    "brc_extended_vector_from_y_minus
       a b c d w y $ (i)
     =
     brc_inverse_y_block
       a b c d y (i div 4) (i mod 4)"
    unfolding brc_extended_vector_from_y_minus_def
    using i_bound
    by simp

  have right:
    "brc_x_from_y_minus a b c d w y $ (i)
     =
     brc_inverse_y_block
       a b c d y (i div 4) (i mod 4)"
    unfolding brc_x_from_y_minus_def
    using True
    by simp

  show ?thesis
    unfolding brc_extend_x_def
    using True left right
    by simp
next
  case False

  have i_eq:
    "i = \<v>"
    using i_bound False
    by simp

  have left:
    "brc_extended_vector_from_y_minus
       a b c d w y $ (\<v>)
     =
     brc_xv1_from_y_minus a b c d w y"
    unfolding brc_extended_vector_from_y_minus_def
      brc_xv1_from_y_minus_def
    using v_form w_pos
    by simp

  show ?thesis
    unfolding brc_extend_x_def
    using i_eq left
    by simp
qed

lemma brc_extended_vector_minus_blocks_sqsum:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_blocks_sqsum a b c d
       (brc_extended_vector_from_y_minus
         a b c d w y) w
     =
     (\<Sum>i\<in>{0..<\<v> + 1}. (y i)^2)"
proof -
  have blocks:
    "y_blocks_sqsum a b c d
       (brc_extended_vector_from_y_minus
         a b c d w y) w
     =
     (\<Sum>h\<in>{0..<w}.
        ((y (4*h))^2 +
         (y (4*h+1))^2 +
         (y (4*h+2))^2 +
         (y (4*h+3))^2))"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    using brc_extended_vector_minus_block_sqsum[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form w_pos _ nz]
      by auto
  qed

  have regroup:
    "(\<Sum>i\<in>{0..<4*w}. (y i)^2)
     =
     (\<Sum>h\<in>{0..<w}.
        ((y (4*h))^2 +
         (y (4*h+1))^2 +
         (y (4*h+2))^2 +
         (y (4*h+3))^2))"
    using sum_four_blocks[
      where w = w and f = "\<lambda>i. (y i)^2"]
    .

  have range:
    "\<v> + 1 = 4*w"
    using v_form w_pos
    by simp

  show ?thesis
    using blocks regroup range
    by simp
qed

lemma brc_minus_weighted_initial:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows
    "\<And>y.
       rat_weighted_linear_squares_from
         (\<v> + 1) 0 (\<v> + 2)
         brc_minus_weight
         (brc_minus_coeff a b c d w)
         y
       =
       rat_diagonal_form
         (\<v> + 1) brc_minus_diagonal y"
proof -
  fix y

  let ?x =
    "brc_x_from_y_minus a b c d w y"

  let ?xv1 =
    "brc_xv1_from_y_minus a b c d w y"

  have diff_nz:
    "\<k> - \<Lambda> \<noteq> 0"
    using block_size_gt_index
    by simp

  have nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
    using abcd diff_nz
    by metis

  have transformed:
    "(\<Sum>r\<in>{0..<\<v>}. (brc_L ?x r)^2)
       + of_nat (\<k> - \<Lambda>) * ?xv1^2
     =
       of_nat \<Lambda> * (t_of ?x)^2
       +
       (\<Sum>h\<in>{0..<w}.
          y_block_sqsum a b c d
            (brc_extend_x ?x ?xv1) h)"
    by (rule brc_x_equation_minus_transformed[OF v_form w_pos abcd])

  have block_entries:
    "brc_extend_x ?x ?xv1 $ (i)
     =
     brc_extended_vector_from_y_minus
       a b c d w y $ (i)"
    if i_bound:
      "i < \<v> + 1"
    for i
    using brc_extended_vector_minus_eq_extend[
      where i = i
        and w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form w_pos i_bound]
    by simp

  have blocks:
    "(\<Sum>h\<in>{0..<w}.
       y_block_sqsum a b c d
         (brc_extend_x ?x ?xv1) h)
     =
     (\<Sum>i\<in>{0..<\<v> + 1}. (y i)^2)"
  proof -
    have block_eq:
      "y_block_sqsum a b c d
         (brc_extend_x ?x ?xv1) h
       =
       y_block_sqsum a b c d
         (brc_extended_vector_from_y_minus
           a b c d w y) h"
      if h_mem:
        "h \<in> {0..<w}"
      for h
    proof -
      have h_lt:
        "h < w"
        using h_mem
        by simp

      have e0:
        "brc_extend_x ?x ?xv1 $ (4*h)
         =
         brc_extended_vector_from_y_minus
           a b c d w y $ (4*h)"
        using block_entries h_lt v_form w_pos
        by simp

      have e1:
        "brc_extend_x ?x ?xv1 $ (4*h+1)
         =
         brc_extended_vector_from_y_minus
           a b c d w y $ (4*h+1)"
        using block_entries h_lt v_form w_pos
        by simp

      have e2:
        "brc_extend_x ?x ?xv1 $ (4*h+2)
         =
         brc_extended_vector_from_y_minus
           a b c d w y $ (4*h+2)"
        using block_entries h_lt v_form w_pos
        by simp

      have e3:
        "brc_extend_x ?x ?xv1 $ (4*h+3)
         =
         brc_extended_vector_from_y_minus
           a b c d w y $ (4*h+3)"
        using block_entries h_lt v_form w_pos
        by simp

      show ?thesis
        unfolding y_block_sqsum_def
        using e0 e1 e2 e3
        by simp
    qed

    have sum_eq:
      "(\<Sum>h\<in>{0..<w}.
         y_block_sqsum a b c d
           (brc_extend_x ?x ?xv1) h)
       =
       y_blocks_sqsum a b c d
         (brc_extended_vector_from_y_minus
           a b c d w y) w"
      using block_eq
      by (intro sum.cong) auto

    show ?thesis
      using sum_eq
        brc_extended_vector_minus_blocks_sqsum[
          where w = w and a = a and b = b
            and c = c and d = d and y = y,
          OF v_form w_pos nz]
      by simp
  qed

  have L_forms:
    "(\<Sum>r\<in>{0..<\<v>}.
       (rat_linear_form (\<v> + 1)
          (brc_minus_coeff a b c d w r) y)^2)
     =
     (\<Sum>r\<in>{0..<\<v>}. (brc_L ?x r)^2)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    using brc_minus_coeff_L_representation[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form w_pos]
      by auto
  qed

  have xv1_form:
    "rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w \<v>) y
     =
     ?xv1"
    using brc_minus_coeff_xv1_representation[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form w_pos]
    by simp

  have y0_form:
    "rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w (\<v> + 1)) y
     =
     t_of ?x"
    using brc_minus_coeff_y0_representation[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form w_pos]
    by simp

  have weighted:
    "rat_weighted_linear_squares_from
       (\<v> + 1) 0 (\<v> + 2)
       brc_minus_weight
       (brc_minus_coeff a b c d w) y
     =
     (\<Sum>r\<in>{0..<\<v>}. (brc_L ?x r)^2)
       + of_nat (\<k> - \<Lambda>) * ?xv1^2
       - of_nat \<Lambda> * (t_of ?x)^2"
  proof -
    show ?thesis
      unfolding rat_weighted_linear_squares_from_def

      using L_forms xv1_form y0_form
      by (simp add: sum.atLeastLessThan_Suc)
  qed

  have diagonal:
    "rat_diagonal_form
       (\<v> + 1) brc_minus_diagonal y
     =
     (\<Sum>i\<in>{0..<\<v> + 1}. (y i)^2)"
    unfolding rat_diagonal_form_def

    by simp

  have rearranged:
    "(\<Sum>r\<in>{0..<\<v>}. (brc_L ?x r)^2)
       + of_nat (\<k> - \<Lambda>) * ?xv1^2
       - of_nat \<Lambda> * (t_of ?x)^2
     =
     (\<Sum>i\<in>{0..<\<v> + 1}. (y i)^2)"
    using transformed blocks
    by simp

  show
    "rat_weighted_linear_squares_from
       (\<v> + 1) 0 (\<v> + 2)
       brc_minus_weight
       (brc_minus_coeff a b c d w) y
     =
     rat_diagonal_form
       (\<v> + 1) brc_minus_diagonal y"
    using weighted diagonal rearranged
    by simp
qed

lemma brc_minus_rational_solution:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         of_nat (\<k> - \<Lambda>) * y^2
         - of_nat \<Lambda> * z^2"
proof -
  have n_pos:
    "0 < \<v> + 1"
    by simp

  have elimination_weights:
    "\<And>q. q < (\<v> + 1) - 1 \<Longrightarrow>
       brc_minus_weight q = 1"
  proof -
    fix q
    assume q_lt:
      "q < (\<v> + 1) - 1"

    have "q < \<v>"
      using q_lt
      by simp

    then show
      "brc_minus_weight q = 1"
      by simp

  qed

  have first_terminal:
    "brc_minus_weight ((\<v> + 1) - 1)
     =
     of_nat (\<k> - \<Lambda>)"
    by simp

  have second_terminal:
    "brc_minus_weight (\<v> + 1)
     =
     - of_nat \<Lambda>"
    by simp

  have diagonal_units:
    "\<And>q. q < (\<v> + 1) - 1 \<Longrightarrow>
       brc_minus_diagonal q = 1"
    by simp

  have diagonal_last:
    "brc_minus_diagonal ((\<v> + 1) - 1) = 1"
    by simp

  have initial:
    "\<And>u.
       rat_weighted_linear_squares_from
         (\<v> + 1) 0 ((\<v> + 1) + 1)
         brc_minus_weight
         (brc_minus_coeff a b c d w)
         u
       =
       rat_diagonal_form
         (\<v> + 1) brc_minus_diagonal u"
    using brc_minus_weighted_initial[
      OF v_form w_pos abcd]
    by simp

  show ?thesis
    using rat_weighted_elimination_terminal_solution_general[
      where n = "\<v> + 1"
        and C = "brc_minus_coeff a b c d w"
        and d = brc_minus_diagonal
        and W = brc_minus_weight
        and alpha = "of_nat (\<k> - \<Lambda>)"
        and beta = "- of_nat \<Lambda>",
      OF n_pos elimination_weights
         first_terminal second_terminal
         diagonal_units diagonal_last initial]
    by simp
qed

lemma brc_minus_rational_solution_exists:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         of_nat (\<k> - \<Lambda>) * y^2
         - of_nat \<Lambda> * z^2"
proof -
  obtain a b c d :: nat where abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
    using sum_of_four_squares[
      of "\<k> - \<Lambda>"]
    by blast

  show ?thesis
    using brc_minus_rational_solution[
      OF v_form w_pos abcd]
    .
qed

end

end
