(* Title: BRC_Plus_Forms
   Author: Craig Alan Feinstein
*)

theory BRC_Plus_Forms
  imports BRC_Reconstruction
begin

section \<open>The case v = 4w + 1\<close>

text \<open>
For order @{term "4 * w + 1 :: nat"}, the inverse four-square
transformation reconstructs the original coordinates from a vector of
new variables. The coefficient functions below express every incidence
linear form, and the distinguished sum of coordinates, in those new
variables. Applying the generic elimination theorem gives the required
rational solution with the plus sign.
\<close>

context ordered_sym_bibd
begin

definition brc_x_from_y_plus ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat vec" where
  "brc_x_from_y_plus a b c d w y =
     vec \<v>
       (\<lambda>i.
          if i < 4*w then
            brc_inverse_y_block
              a b c d y (i div 4) (i mod 4)
          else
            y i)"

lemma brc_x_from_y_plus_block:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes h_lt:
    "h < w"
  assumes j_lt:
    "j < 4"
  shows
    "brc_x_from_y_plus a b c d w y
       $ (4*h+j)
     =
     brc_inverse_y_block a b c d y h j"
proof -
  have index_lt:
    "4*h+j < \<v>"
    using v_form h_lt j_lt
    by simp

  have before_last:
    "4*h+j < 4*w"
    using h_lt j_lt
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
    unfolding brc_x_from_y_plus_def
    using index_lt before_last div mod
    by simp
qed

lemma brc_x_from_y_plus_last:
  assumes v_form:
    "\<v> = 4 * w + 1"
  shows
    "brc_x_from_y_plus a b c d w y
       $ (4*w)
     =
     y (4*w)"
proof -
  have index_lt:
    "4*w < \<v>"
    using v_form
    by simp

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using index_lt
    by simp
qed

lemma brc_x_from_y_plus_block_sqsum:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes h_lt:
    "h < w"
  assumes nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_block_sqsum a b c d
       (brc_x_from_y_plus a b c d w y) h
     =
     (y (4*h))^2 +
     (y (4*h+1))^2 +
     (y (4*h+2))^2 +
     (y (4*h+3))^2"
proof -
  let ?x =
    "brc_x_from_y_plus a b c d w y"

  have x0:
    "?x $ (4*h)
     =
     brc_inverse_y_block a b c d y h 0"
    using brc_x_from_y_plus_block[
      where w = w and h = h and j = 0
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form h_lt]
    by simp

  have x1:
    "?x $ (4*h+1)
     =
     brc_inverse_y_block a b c d y h 1"
    using brc_x_from_y_plus_block[
      where w = w and h = h and j = 1
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form h_lt]
    by simp

  have x2:
    "?x $ (4*h+2)
     =
     brc_inverse_y_block a b c d y h 2"
    using brc_x_from_y_plus_block[
      where w = w and h = h and j = 2
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form h_lt]
    by simp

  have x3:
    "?x $ (4*h+3)
     =
     brc_inverse_y_block a b c d y h 3"
    using brc_x_from_y_plus_block[
      where w = w and h = h and j = 3
        and a = a and b = b and c = c and d = d
        and y = y,
      OF v_form h_lt]
    by simp

  have forward:
    "y_of
      ((a,b,c,d),
       (?x $ (4*h),
        ?x $ (4*h+1),
        ?x $ (4*h+2),
        ?x $ (4*h+3)))
     =
     (y (4*h),
      y (4*h+1),
      y (4*h+2),
      y (4*h+3))"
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

lemma brc_x_from_y_plus_blocks_sqsum:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_blocks_sqsum a b c d
       (brc_x_from_y_plus a b c d w y) w
     =
     (\<Sum>i\<in>{0..<4*w}. (y i)^2)"
proof -
  have blocks:
    "y_blocks_sqsum a b c d
       (brc_x_from_y_plus a b c d w y) w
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
    using brc_x_from_y_plus_block_sqsum[
      where w = w and a = a and b = b
        and c = c and d = d and y = y,
      OF v_form _ nz]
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

  show ?thesis
    using blocks regroup
    by simp
qed

abbreviation brc_plus_coeff ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> rat" where
  "brc_plus_coeff a b c d w r j \<equiv>
     (if r < \<v> then
        brc_L
          (brc_x_from_y_plus
            a b c d w
            (rat_unit_coordinate j))
          r
      else
        t_of
          (brc_x_from_y_plus
            a b c d w
            (rat_unit_coordinate j)))"

abbreviation brc_plus_weight ::
  "nat \<Rightarrow> rat" where
  "brc_plus_weight r \<equiv>
     (if r < \<v> then 1 else - of_nat \<Lambda>)"

abbreviation brc_plus_diagonal ::
  "nat \<Rightarrow> rat" where
  "brc_plus_diagonal j \<equiv>
     (if j < \<v> - 1 then
        1
      else
        of_nat (\<k> - \<Lambda>))"

lemma brc_x_from_y_plus_add:
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_plus a b c d w
       (\<lambda>j. y j + z j) $ (i)
     =
     brc_x_from_y_plus a b c d w y $ (i)
     +
     brc_x_from_y_plus a b c d w z $ (i)"
proof (cases "i < 4*w")
  case True

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using i_bound True
      brc_inverse_y_block_add[
        where a = a and b = b and c = c and d = d
          and y = y and z = z
          and h = "i div 4" and j = "i mod 4"]
    by simp
next
  case False

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using i_bound False
    by simp
qed

lemma brc_x_from_y_plus_scale:
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_plus a b c d w
       (\<lambda>j. u * y j) $ (i)
     =
     u *
     brc_x_from_y_plus a b c d w y $ (i)"
proof (cases "i < 4*w")
  case True

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using i_bound True
      brc_inverse_y_block_scale[
        where a = a and b = b and c = c and d = d
          and u = u and y = y
          and h = "i div 4" and j = "i mod 4"]
    by simp
next
  case False

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using i_bound False
    by simp
qed

lemma brc_x_from_y_plus_cong:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes i_bound:
    "i < \<v>"
  assumes agree:
    "\<And>t. t < \<v> \<Longrightarrow> y t = z t"
  shows
    "brc_x_from_y_plus a b c d w y $ (i)
     =
     brc_x_from_y_plus a b c d w z $ (i)"
proof (cases "i < 4*w")
  case True

  let ?h = "i div 4"

  have h_lt:
    "?h < w"
    using True
    by (simp add: div_less_iff_less_mult)

  have b0:
    "4*?h < \<v>"
    using h_lt v_form
    by simp

  have b1:
    "4*?h+1 < \<v>"
    using h_lt v_form
    by simp

  have b2:
    "4*?h+2 < \<v>"
    using h_lt v_form
    by simp

  have b3:
    "4*?h+3 < \<v>"
    using h_lt v_form
    by simp

  have y0:
    "y (4*?h) = z (4*?h)"
    using agree[OF b0] .

  have y1:
    "y (4*?h+1) = z (4*?h+1)"
    using agree[OF b1] .

  have y2:
    "y (4*?h+2) = z (4*?h+2)"
    using agree[OF b2] .

  have y3:
    "y (4*?h+3) = z (4*?h+3)"
    using agree[OF b3] .

  show ?thesis
    unfolding brc_x_from_y_plus_def
      brc_inverse_y_block_def
    using i_bound True y0 y1 y2 y3
    by simp
next
  case False

  have yi:
    "y i = z i"
    using agree[OF i_bound] .

  show ?thesis
    unfolding brc_x_from_y_plus_def
    using i_bound False yi
    by simp
qed

lemma brc_x_from_y_plus_basis:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_plus a b c d w y $ (i)
     =
     brc_x_from_y_plus a b c d w
       (rat_basis_expansion \<v> y) $ (i)"
proof -
  have agree:
    "\<And>t. t < \<v> \<Longrightarrow>
       y t = rat_basis_expansion \<v> y t"
  proof -
    fix t
    assume t_bound:
      "t < \<v>"

    show
      "y t = rat_basis_expansion \<v> y t"
      using rat_basis_expansion_inside[
        where n = \<v> and y = y and t = t,
        OF t_bound]
      by simp
  qed

  show ?thesis
    using brc_x_from_y_plus_cong[
      where i = i
        and a = a and b = b and c = c and d = d
        and w = w
        and y = y
        and z = "rat_basis_expansion \<v> y",
      OF v_form i_bound agree]
    .
qed

lemma brc_x_from_y_plus_linear_expansion:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_plus a b c d w y $ (i)
     =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        brc_x_from_y_plus a b c d w
          (rat_unit_coordinate j) $ (i))"
apply (rule rat_function_linear_expansion)
    apply (rule brc_x_from_y_plus_add[OF i_bound])
   apply (rule brc_x_from_y_plus_scale[OF i_bound])
  by (rule brc_x_from_y_plus_basis[OF v_form i_bound])

lemma brc_plus_coeff_L_representation:
  assumes v_form:
    "\<v> = 4 * w + 1"
  assumes r_bound:
    "r < \<v>"
  shows
    "brc_L
       (brc_x_from_y_plus a b c d w y) r
     =
     rat_linear_form \<v>
       (brc_plus_coeff a b c d w r)
       y"
proof -
  let ?X =
    "brc_x_from_y_plus a b c d w"

  have entry:
    "?X y $ (h)
     =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        ?X (rat_unit_coordinate j) $ (h))"
    if h_bound:
      "h \<in> {0..<\<v>}"
    for h
    using brc_x_from_y_plus_linear_expansion[
      where i = h
        and a = a and b = b and c = c and d = d
        and w = w and y = y,
      OF v_form]
      h_bound
    by simp

  have expanded:
    "brc_L (?X y) r
     =
     (\<Sum>h\<in>{0..<\<v>}.
        of_int (N $$ (h,r)) *
        (\<Sum>j\<in>{0..<\<v>}.
           y j *
           ?X (rat_unit_coordinate j) $ (h)))"
    unfolding brc_L_def
    using entry
    by (intro sum.cong) auto

  also have
    "... =
     (\<Sum>h\<in>{0..<\<v>}.
        \<Sum>j\<in>{0..<\<v>}.
          of_int (N $$ (h,r)) *
          (y j *
           ?X (rat_unit_coordinate j) $ (h)))"
    by (simp only: sum_distrib_left)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        \<Sum>h\<in>{0..<\<v>}.
          of_int (N $$ (h,r)) *
          (y j *
           ?X (rat_unit_coordinate j) $ (h)))"
    by (rule sum.swap)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        (\<Sum>h\<in>{0..<\<v>}.
           of_int (N $$ (h,r)) *
           ?X (rat_unit_coordinate j) $ (h)))"
    apply (rule sum.cong)
     apply (rule refl)
    apply (simp add:
        sum_distrib_left
        mult.assoc
        mult.left_commute
        mult.commute)
    done

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        brc_L
          (?X (rat_unit_coordinate j)) r)"
    unfolding brc_L_def
    by simp

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        brc_plus_coeff a b c d w r j *
        y j)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    using r_bound

      by (simp add: mult.commute)
  qed

  also have
    "... =
     rat_linear_form \<v>
       (brc_plus_coeff a b c d w r)
       y"
    unfolding rat_linear_form_def
    by simp

  finally show ?thesis .
qed

lemma brc_plus_coeff_y0_representation:
  assumes v_form:
    "\<v> = 4 * w + 1"
  shows
    "t_of
       (brc_x_from_y_plus a b c d w y)
     =
     rat_linear_form \<v>
       (brc_plus_coeff a b c d w \<v>)
       y"
proof -
  let ?X =
    "brc_x_from_y_plus a b c d w"

  have entry:
    "?X y $ (h)
     =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        ?X (rat_unit_coordinate j) $ (h))"
    if h_mem:
      "h \<in> {0..<\<v>}"
    for h
    using brc_x_from_y_plus_linear_expansion[
      where i = h
        and a = a and b = b and c = c and d = d
        and w = w and y = y,
      OF v_form]
      h_mem
    by simp

  have expanded:
    "t_of (?X y)
     =
     (\<Sum>h\<in>{0..<\<v>}.
        \<Sum>j\<in>{0..<\<v>}.
          y j *
          ?X (rat_unit_coordinate j) $ (h))"
    unfolding t_of_def
    using entry
    by (intro sum.cong) auto

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        \<Sum>h\<in>{0..<\<v>}.
          y j *
          ?X (rat_unit_coordinate j) $ (h))"
    by (rule sum.swap)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        (\<Sum>h\<in>{0..<\<v>}.
           ?X (rat_unit_coordinate j) $ (h)))"
  proof (rule sum.cong)
    show "{0..<\<v>} = {0..<\<v>}"
      by simp
  next
    fix j
    assume j_mem:
      "j \<in> {0..<\<v>}"

    show
      "(\<Sum>h\<in>{0..<\<v>}.
         y j *
         ?X (rat_unit_coordinate j) $ (h))
       =
       y j *
       (\<Sum>h\<in>{0..<\<v>}.
          ?X (rat_unit_coordinate j) $ (h))"
      by (metis sum_distrib_left)
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        y j *
        t_of
          (?X (rat_unit_coordinate j)))"
    by (simp only: t_of_def)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v>}.
        brc_plus_coeff a b c d w \<v> j *
        y j)"

    by (intro sum.cong) (auto simp: mult.commute)

  also have
    "... =
     rat_linear_form \<v>
       (brc_plus_coeff a b c d w \<v>)
       y"
    unfolding rat_linear_form_def
    by simp

  finally show ?thesis .
qed

end

end
