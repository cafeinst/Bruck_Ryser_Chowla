(* Title: BRC_Plus
   Author: Craig Alan Feinstein
*)

theory BRC_Plus
  imports BRC_Plus_Forms
begin

section \<open>The positive sign in the terminal equation\<close>

context ordered_sym_bibd
begin

lemma brc_plus_weighted_initial:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows
    "\<And>y.
       rat_weighted_linear_squares_from
         \<v> 0 (\<v> + 1)
         brc_plus_weight
         (brc_plus_coeff a b c d w)
         y
       =
       rat_diagonal_form \<v>
         brc_plus_diagonal y"
proof -
  fix y

  let ?X =
    "brc_x_from_y_plus a b c d w y"

  have diff_nz:
    "\<k> - \<Lambda> \<noteq> 0"
    using block_size_gt_index
    by simp

  have nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
    using abcd diff_nz
    by metis

  have transformed:
    "(\<Sum>r\<in>{0..<\<v>}. (brc_L ?X r)^2)
     =
     of_nat \<Lambda> * (t_of ?X)^2
     +
     y_blocks_sqsum a b c d ?X w
     +
     of_nat (\<k> - \<Lambda>) * (?X $ (4*w))^2"
    using brc_x_equation_in_linear_forms[
      where w = w and a = a and b = b and c = c and d = d
        and x = ?X,
      OF v_form abcd]
    .

  have blocks:
    "y_blocks_sqsum a b c d ?X w
     =
     (\<Sum>j\<in>{0..<\<v> - 1}. (y j)^2)"
  proof -
    have recovered:
      "y_blocks_sqsum a b c d ?X w
       =
       (\<Sum>j\<in>{0..<4*w}. (y j)^2)"
      using brc_x_from_y_plus_blocks_sqsum[
        where w = w and a = a and b = b
          and c = c and d = d and y = y,
        OF v_form nz]
      .

    have range:
      "4*w = \<v> - 1"
      using v_form
      by simp

    show ?thesis
      using recovered range
      by simp
  qed

  have last:
    "?X $ (4*w) = y (\<v> - 1)"
  proof -
    have entry:
      "?X $ (4*w) = y (4*w)"
      using brc_x_from_y_plus_last[
        where w = w and a = a and b = b
          and c = c and d = d and y = y,
        OF v_form]
      .

    show ?thesis
      using entry v_form
      by simp
  qed

  have L_forms:
    "(\<Sum>r\<in>{0..<\<v>}.
       (rat_linear_form \<v>
          (brc_plus_coeff a b c d w r) y)^2)
     =
     (\<Sum>r\<in>{0..<\<v>}. (brc_L ?X r)^2)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    using brc_plus_coeff_L_representation[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form]
      by auto
  qed

  have y0_form:
    "rat_linear_form \<v>
       (brc_plus_coeff a b c d w \<v>) y
     =
     t_of ?X"
    using brc_plus_coeff_y0_representation[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form]
    by simp

  have weighted:
    "rat_weighted_linear_squares_from
       \<v> 0 (\<v> + 1)
       brc_plus_weight
       (brc_plus_coeff a b c d w) y
     =
     (\<Sum>r\<in>{0..<\<v>}. (brc_L ?X r)^2)
     -
     of_nat \<Lambda> * (t_of ?X)^2"
  proof -
    have split:
      "(\<Sum>r\<in>{0..<\<v> + 1}.
         brc_plus_weight r *
         (rat_linear_form \<v>
           (brc_plus_coeff a b c d w r) y)^2)
       =
       (\<Sum>r\<in>{0..<\<v>}.
          brc_plus_weight r *
          (rat_linear_form \<v>
            (brc_plus_coeff a b c d w r) y)^2)
       +
       brc_plus_weight \<v> *
         (rat_linear_form \<v>
           (brc_plus_coeff a b c d w \<v>) y)^2"
      by (simp add: sum.atLeastLessThan_Suc)

    show ?thesis
      unfolding rat_weighted_linear_squares_from_def
      using split L_forms y0_form

      by simp
  qed

  have diagonal:
    "rat_diagonal_form \<v> brc_plus_diagonal y
     =
     (\<Sum>j\<in>{0..<\<v> - 1}. (y j)^2)
     +
     of_nat (\<k> - \<Lambda>) * (y (\<v> - 1))^2"
  proof -
    have v_pos:
      "0 < \<v>"
      using v_form
      by simp

    obtain t where v_eq:
      "\<v> = Suc t"
      using v_pos
      by (cases \<v>) auto

    show ?thesis
      unfolding rat_diagonal_form_def

      using v_eq
      by (simp add: sum.atLeastLessThan_Suc)
  qed

  have rearranged:
    "(\<Sum>r\<in>{0..<\<v>}. (brc_L ?X r)^2)
     -
     of_nat \<Lambda> * (t_of ?X)^2
     =
     (\<Sum>j\<in>{0..<\<v> - 1}. (y j)^2)
     +
     of_nat (\<k> - \<Lambda>) * (y (\<v> - 1))^2"
  proof -
    have
      "(\<Sum>r\<in>{0..<\<v>}. (brc_L ?X r)^2)
       =
       of_nat \<Lambda> * (t_of ?X)^2
       +
       (\<Sum>j\<in>{0..<\<v> - 1}. (y j)^2)
       +
       of_nat (\<k> - \<Lambda>) * (y (\<v> - 1))^2"
      using transformed blocks last
      by simp

    then show ?thesis
      by simp
  qed

  show
    "rat_weighted_linear_squares_from
       \<v> 0 (\<v> + 1)
       brc_plus_weight
       (brc_plus_coeff a b c d w) y
     =
     rat_diagonal_form \<v>
       brc_plus_diagonal y"
    using weighted diagonal rearranged
    by simp
qed

lemma brc_plus_rational_solution:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         of_nat (\<k> - \<Lambda>) * y^2 +
         of_nat \<Lambda> * z^2"
proof -
  have v_pos:
    "0 < \<v>"
    using v_non_zero
    by simp

  have weights:
    "\<And>q. q < \<v> \<Longrightarrow> brc_plus_weight q = 1"
    by simp

  have carried:
    "brc_plus_weight \<v> = - of_nat \<Lambda>"
    by simp

  have units:
    "\<And>q. q < \<v> - 1 \<Longrightarrow>
       brc_plus_diagonal q = 1"
    by simp

  have last:
    "brc_plus_diagonal (\<v> - 1)
     =
     of_nat (\<k> - \<Lambda>)"
    by simp

  have initial:
    "\<And>u.
       rat_weighted_linear_squares_from
         \<v> 0 (\<v> + 1)
         brc_plus_weight
         (brc_plus_coeff a b c d w)
         u
       =
       rat_diagonal_form \<v>
         brc_plus_diagonal u"
    using brc_plus_weighted_initial[
      OF v_form abcd]
    .

  show ?thesis
    using rat_weighted_elimination_nontrivial_solution[
      where n = \<v>
        and C = "brc_plus_coeff a b c d w"
        and d = brc_plus_diagonal
        and W = brc_plus_weight
        and lam = "of_nat \<Lambda>"
        and delta = "of_nat (\<k> - \<Lambda>)",
      OF v_pos weights carried units last initial]
    .
qed

lemma brc_plus_rational_solution_exists:
  assumes v_form:
    "\<v> = 4 * w + 1"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         of_nat (\<k> - \<Lambda>) * y^2 +
         of_nat \<Lambda> * z^2"
proof -
  obtain a b c d :: nat where abcd:
    "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
    using sum_of_four_squares[
      of "\<k> - \<Lambda>"]
    by blast

  show ?thesis
    using brc_plus_rational_solution[
      OF v_form abcd]
    .
qed

end

end
