(* Title: BRC_Minus_Forms
   Author: Craig Alan Feinstein
*)

theory BRC_Minus_Forms
  imports BRC_Reconstruction
begin

context ordered_sym_bibd
begin

section \<open>The case v = 4w - 1\<close>

text \<open>
For order @{term "4 * w - 1 :: nat"}, one auxiliary coordinate completes
the coordinates to blocks of four. Its diagonal coefficient has the
opposite sign, which produces the minus sign in the terminal
Bruck-Ryser-Chowla equation.
\<close>

definition brc_x_from_y_minus ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat vec" where
  "brc_x_from_y_minus a b c d w y =
     vec \<v>
       (\<lambda>i.
          brc_inverse_y_block
            a b c d y
            (i div 4) (i mod 4))"

definition brc_xv1_from_y_minus ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat" where
  "brc_xv1_from_y_minus a b c d w y =
     brc_inverse_y_block
       a b c d y
       ((\<v>) div 4) ((\<v>) mod 4)"

abbreviation brc_minus_coeff ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> rat" where
  "brc_minus_coeff a b c d w r j \<equiv>
     (if r < \<v> then
        brc_L
          (brc_x_from_y_minus
            a b c d w
            (rat_unit_coordinate j))
          r
      else if r = \<v> then
        brc_xv1_from_y_minus
          a b c d w
          (rat_unit_coordinate j)
      else
        t_of
          (brc_x_from_y_minus
            a b c d w
            (rat_unit_coordinate j)))"

abbreviation brc_minus_diagonal ::
  "nat \<Rightarrow> rat" where
  "brc_minus_diagonal j \<equiv> 1"

abbreviation brc_minus_weight ::
  "nat \<Rightarrow> rat" where
  "brc_minus_weight r \<equiv>
     (if r < \<v> then
        1
      else if r = \<v> then
        of_nat (\<k> - \<Lambda>)
      else
        - of_nat \<Lambda>)"

lemma brc_x_from_y_minus_add:
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_minus a b c d w
       (\<lambda>j. y j + z j) $ (i)
     =
     brc_x_from_y_minus a b c d w y $ (i)
     +
     brc_x_from_y_minus a b c d w z $ (i)"
proof -
  show ?thesis
    unfolding brc_x_from_y_minus_def
    using i_bound
      brc_inverse_y_block_add[
        where a = a and b = b and c = c and d = d
          and y = y and z = z
          and h = "i div 4" and j = "i mod 4"]
    by simp
qed

lemma brc_x_from_y_minus_scale:
  assumes i_bound:
    "i < \<v>"
  shows
    "brc_x_from_y_minus a b c d w
       (\<lambda>j. u * y j) $ (i)
     =
     u *
     brc_x_from_y_minus a b c d w y $ (i)"
proof -
  show ?thesis
    unfolding brc_x_from_y_minus_def
    using i_bound
      brc_inverse_y_block_scale[
        where a = a and b = b and c = c and d = d
          and u = u and y = y
          and h = "i div 4" and j = "i mod 4"]
    by simp
qed

lemma brc_xv1_from_y_minus_add:
  "brc_xv1_from_y_minus a b c d w
      (\<lambda>j. y j + z j)
   =
   brc_xv1_from_y_minus a b c d w y
   +
   brc_xv1_from_y_minus a b c d w z"
  unfolding brc_xv1_from_y_minus_def
  using brc_inverse_y_block_add[
    where a = a and b = b and c = c and d = d
      and y = y and z = z
      and h = "\<v> div 4" and j = "\<v> mod 4"]
  by simp

lemma brc_xv1_from_y_minus_scale:
  "brc_xv1_from_y_minus a b c d w
      (\<lambda>j. u * y j)
   =
   u * brc_xv1_from_y_minus a b c d w y"
  unfolding brc_xv1_from_y_minus_def
  using brc_inverse_y_block_scale[
    where a = a and b = b and c = c and d = d
      and u = u and y = y
      and h = "\<v> div 4" and j = "\<v> mod 4"]
  by simp

definition brc_extended_x_from_y_minus ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> rat" where
  "brc_extended_x_from_y_minus a b c d w y i =
     (if i < \<v> then
        brc_x_from_y_minus a b c d w y $ (i)
      else
        brc_xv1_from_y_minus a b c d w y)"

lemma brc_extended_x_from_y_minus_add:
  assumes i_bound:
    "i < \<v> + 1"
  shows
    "brc_extended_x_from_y_minus a b c d w
       (\<lambda>j. y j + z j) i
     =
     brc_extended_x_from_y_minus a b c d w y i
     +
     brc_extended_x_from_y_minus a b c d w z i"
proof (cases "i < \<v>")
  case True

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
    using True
      brc_x_from_y_minus_add[
        where i = i and a = a and b = b
          and c = c and d = d and w = w
          and y = y and z = z,
        OF True]
    by simp
next
  case False

  have i_eq:
    "i = \<v>"
    using i_bound False
    by simp

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
    using False i_eq
      brc_xv1_from_y_minus_add[
        where a = a and b = b and c = c and d = d
          and w = w and y = y and z = z]
    by simp
qed

lemma brc_extended_x_from_y_minus_scale:
  assumes i_bound:
    "i < \<v> + 1"
  shows
    "brc_extended_x_from_y_minus a b c d w
       (\<lambda>j. u * y j) i
     =
     u *
     brc_extended_x_from_y_minus a b c d w y i"
proof (cases "i < \<v>")
  case True

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
    using True
      brc_x_from_y_minus_scale[
        where i = i and a = a and b = b
          and c = c and d = d and w = w
          and u = u and y = y,
        OF True]
    by simp
next
  case False

  have i_eq:
    "i = \<v>"
    using i_bound False
    by simp

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
    using False i_eq
      brc_xv1_from_y_minus_scale[
        where a = a and b = b and c = c and d = d
          and w = w and u = u and y = y]
    by simp
qed

lemma brc_extended_x_from_y_minus_cong:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes i_bound:
    "i < \<v> + 1"
  assumes agree:
    "\<And>t. t < \<v> + 1 \<Longrightarrow> y t = z t"
  shows
    "brc_extended_x_from_y_minus a b c d w y i
     =
     brc_extended_x_from_y_minus a b c d w z i"
proof (cases "i < \<v>")
  case True

  let ?h = "i div 4"

  have i_lt_4w:
    "i < 4*w"
    using True v_form w_pos
    by simp

  have h_lt:
    "?h < w"
    using i_lt_4w
    by (simp add: div_less_iff_less_mult)

  have b0:
    "4*?h < \<v> + 1"
    using h_lt v_form w_pos
    by simp

  have b1:
    "4*?h+1 < \<v> + 1"
    using h_lt v_form w_pos
    by simp

  have b2:
    "4*?h+2 < \<v> + 1"
    using h_lt v_form w_pos
    by simp

  have b3:
    "4*?h+3 < \<v> + 1"
    using h_lt v_form w_pos
    by simp

  have block:
    "brc_inverse_y_block a b c d y ?h (i mod 4)
     =
     brc_inverse_y_block a b c d z ?h (i mod 4)"
    using brc_inverse_y_block_cong[
      where a = a and b = b and c = c and d = d
        and y = y and z = z and h = ?h and j = "i mod 4",
      OF agree[OF b0] agree[OF b1]
         agree[OF b2] agree[OF b3]]
    .

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
      brc_x_from_y_minus_def
    using True block
    by simp
next
  case False

  have i_eq:
    "i = \<v>"
    using i_bound False
    by simp

  have v_div:
    "\<v> div 4 = w - 1"
    using v_form w_pos
    by simp

  obtain s where w_eq:
    "w = Suc s"
    using w_pos
    by (cases w) auto

  have v_eq:
    "\<v> = 4*s + 3"
    using v_form w_eq
    by simp

  have v_mod:
    "\<v> mod 4 = 3"
    using v_eq
    by simp

  have b0:
    "4*(w-1) < \<v> + 1"
    using v_form w_pos
    by simp

  have b1:
    "4*(w-1)+1 < \<v> + 1"
    using v_form w_pos
    by simp

  have b2:
    "4*(w-1)+2 < \<v> + 1"
    using v_form w_pos
    by simp

  have b3:
    "4*(w-1)+3 < \<v> + 1"
    using v_form w_pos
    by simp

  have block:
    "brc_xv1_from_y_minus a b c d w y
     =
     brc_xv1_from_y_minus a b c d w z"
    unfolding brc_xv1_from_y_minus_def
    using v_div v_mod
      brc_inverse_y_block_cong[
        where a = a and b = b and c = c and d = d
          and y = y and z = z and h = "w-1" and j = 3,
        OF agree[OF b0] agree[OF b1]
           agree[OF b2] agree[OF b3]]
    by simp

  show ?thesis
    unfolding brc_extended_x_from_y_minus_def
    using False i_eq block
    by simp
qed

lemma brc_extended_x_from_y_minus_basis:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes i_bound:
    "i < \<v> + 1"
  shows
    "brc_extended_x_from_y_minus a b c d w y i
     =
     brc_extended_x_from_y_minus a b c d w
       (rat_basis_expansion (\<v> + 1) y) i"
proof -
  have agree:
    "\<And>t. t < \<v> + 1 \<Longrightarrow>
       y t =
       rat_basis_expansion (\<v> + 1) y t"
  proof -
    fix t
    assume t_bound:
      "t < \<v> + 1"

    show
      "y t =
       rat_basis_expansion (\<v> + 1) y t"
      using rat_basis_expansion_inside[
        where n = "\<v> + 1"
          and y = y and t = t,
        OF t_bound]
      by simp
  qed

  show ?thesis
    using brc_extended_x_from_y_minus_cong[
      where i = i
        and a = a and b = b and c = c and d = d
        and w = w
        and y = y
        and z = "rat_basis_expansion (\<v> + 1) y",
      OF v_form w_pos i_bound agree]
    .
qed

lemma brc_extended_x_from_y_minus_linear_expansion:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes i_bound:
    "i < \<v> + 1"
  shows
    "brc_extended_x_from_y_minus a b c d w y i
     =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        brc_extended_x_from_y_minus a b c d w
          (rat_unit_coordinate j) i)"
apply (rule rat_function_linear_expansion)
    apply (rule brc_extended_x_from_y_minus_add[OF i_bound])
   apply (rule brc_extended_x_from_y_minus_scale[OF i_bound])
  by (rule brc_extended_x_from_y_minus_basis[OF v_form w_pos i_bound])

lemma brc_minus_coeff_xv1_representation:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  shows
    "brc_xv1_from_y_minus a b c d w y
     =
     rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w \<v>)
       y"
proof -
  have expansion:
    "brc_extended_x_from_y_minus a b c d w y \<v>
     =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        brc_extended_x_from_y_minus a b c d w
          (rat_unit_coordinate j) \<v>)"
    using brc_extended_x_from_y_minus_linear_expansion[
      where i = \<v>
        and a = a and b = b and c = c and d = d
        and w = w and y = y,
      OF v_form w_pos]
    by simp

  have left:
    "brc_extended_x_from_y_minus a b c d w y \<v>
     =
     brc_xv1_from_y_minus a b c d w y"
    unfolding brc_extended_x_from_y_minus_def
    by simp

  have right:
    "(\<Sum>j\<in>{0..<\<v> + 1}.
       y j *
       brc_extended_x_from_y_minus a b c d w
         (rat_unit_coordinate j) \<v>)
     =
     (\<Sum>j\<in>{0..<\<v> + 1}.
       brc_minus_coeff a b c d w \<v> j *
       y j)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    unfolding brc_extended_x_from_y_minus_def

      by (simp add: mult.commute)
  qed

  show ?thesis
    unfolding rat_linear_form_def
    using expansion left right
    by simp
qed

lemma brc_minus_coeff_y0_representation:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  shows
    "t_of
       (brc_x_from_y_minus a b c d w y)
     =
     rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w (\<v> + 1))
       y"
proof -
  let ?E =
    "brc_extended_x_from_y_minus a b c d w"

  have original:
    "brc_x_from_y_minus a b c d w y $ (h)
     =
     ?E y h"
    if h_bound:
      "h < \<v>"
    for h
    using h_bound
    unfolding brc_extended_x_from_y_minus_def
    by simp

  have entry:
    "?E y h
     =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        ?E (rat_unit_coordinate j) h)"
    if h_bound:
      "h < \<v>"
    for h
    using brc_extended_x_from_y_minus_linear_expansion[
      where i = h
        and a = a and b = b and c = c and d = d
        and w = w and y = y,
      OF v_form w_pos]
      h_bound
    by simp

  have expanded:
    "t_of
       (brc_x_from_y_minus a b c d w y)
     =
     (\<Sum>h\<in>{0..<\<v>}.
        \<Sum>j\<in>{0..<\<v> + 1}.
          y j *
          ?E (rat_unit_coordinate j) h)"
    unfolding t_of_def
    using original entry
    by (intro sum.cong) auto

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        \<Sum>h\<in>{0..<\<v>}.
          y j *
          ?E (rat_unit_coordinate j) h)"
    by (rule sum.swap)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        (\<Sum>h\<in>{0..<\<v>}.
           ?E (rat_unit_coordinate j) h))"
  proof (rule sum.cong)
    show "{0..<\<v> + 1} = {0..<\<v> + 1}"
      by simp
  next
    fix j
    assume j_mem:
      "j \<in> {0..<\<v> + 1}"

    show
      "(\<Sum>h\<in>{0..<\<v>}.
         y j * ?E (rat_unit_coordinate j) h)
       =
       y j *
       (\<Sum>h\<in>{0..<\<v>}.
          ?E (rat_unit_coordinate j) h)"
      by (metis sum_distrib_left)
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        t_of
          (brc_x_from_y_minus a b c d w
            (rat_unit_coordinate j)))"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    unfolding t_of_def
      brc_extended_x_from_y_minus_def
      by simp
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        brc_minus_coeff a b c d w (\<v> + 1) j *
        y j)"

    by (intro sum.cong) (auto simp: mult.commute)

  also have
    "... =
     rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w (\<v> + 1))
       y"
    unfolding rat_linear_form_def
    by simp

  finally show ?thesis .
qed

lemma brc_minus_coeff_L_representation:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  assumes r_bound:
    "r < \<v>"
  shows
    "brc_L
       (brc_x_from_y_minus a b c d w y) r
     =
     rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w r)
       y"
proof -
  let ?E =
    "brc_extended_x_from_y_minus a b c d w"

  have entry:
    "brc_x_from_y_minus a b c d w y $ (h)
     =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        ?E (rat_unit_coordinate j) h)"
    if h_mem:
      "h \<in> {0..<\<v>}"
    for h
  proof -
    have h_bound:
      "h < \<v>"
      using h_mem
      by simp

    have original:
      "brc_x_from_y_minus a b c d w y $ (h)
       =
       ?E y h"
      using h_bound
      unfolding brc_extended_x_from_y_minus_def
      by simp

    have expansion:
      "?E y h
       =
       (\<Sum>j\<in>{0..<\<v> + 1}.
          y j *
          ?E (rat_unit_coordinate j) h)"
      using brc_extended_x_from_y_minus_linear_expansion[
        where i = h
          and a = a and b = b and c = c and d = d
          and w = w and y = y,
        OF v_form w_pos]
        h_bound
      by simp

    show ?thesis
      using original expansion
      by simp
  qed

  have expanded:
    "brc_L
       (brc_x_from_y_minus a b c d w y) r
     =
     (\<Sum>h\<in>{0..<\<v>}.
        of_int (N $$ (h,r)) *
        (\<Sum>j\<in>{0..<\<v> + 1}.
           y j *
           ?E (rat_unit_coordinate j) h))"
    unfolding brc_L_def
    using entry
    by (intro sum.cong) auto

  also have
    "... =
     (\<Sum>h\<in>{0..<\<v>}.
        \<Sum>j\<in>{0..<\<v> + 1}.
          of_int (N $$ (h,r)) *
          (y j *
           ?E (rat_unit_coordinate j) h))"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
      apply (simp only: sum_distrib_left)
      done
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        \<Sum>h\<in>{0..<\<v>}.
          of_int (N $$ (h,r)) *
          (y j *
           ?E (rat_unit_coordinate j) h))"
    by (rule sum.swap)

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        (\<Sum>h\<in>{0..<\<v>}.
           of_int (N $$ (h,r)) *
           ?E (rat_unit_coordinate j) h))"
  proof (rule sum.cong)
    show "{0..<\<v> + 1} = {0..<\<v> + 1}"
      by simp
  next
    fix j
    assume j_mem:
      "j \<in> {0..<\<v> + 1}"

    show
      "(\<Sum>h\<in>{0..<\<v>}.
         of_int (N $$ (h,r)) *
         (y j * ?E (rat_unit_coordinate j) h))
       =
       y j *
       (\<Sum>h\<in>{0..<\<v>}.
          of_int (N $$ (h,r)) *
          ?E (rat_unit_coordinate j) h)"
      apply (simp only: sum_distrib_left)
      apply (rule sum.cong)
       apply (rule refl)
      apply (simp add:
          mult.assoc mult.left_commute mult.commute)
      done
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        y j *
        brc_L
          (brc_x_from_y_minus a b c d w
            (rat_unit_coordinate j)) r)"
  proof (rule sum.cong)
    show "{0..<\<v> + 1} = {0..<\<v> + 1}"
      by simp
  next
    fix j
    assume j_mem:
      "j \<in> {0..<\<v> + 1}"

    have inner:
      "(\<Sum>h\<in>{0..<\<v>}.
         of_int (N $$ (h,r)) *
         ?E (rat_unit_coordinate j) h)
       =
       brc_L
         (brc_x_from_y_minus a b c d w
           (rat_unit_coordinate j)) r"
    proof -
      show ?thesis
        unfolding brc_L_def
      proof (rule sum.cong)
        show "{0..<\<v>} = {0..<\<v>}"
          by simp
      next
        fix h
        assume h_mem:
          "h \<in> {0..<\<v>}"

        have h_bound:
          "h < \<v>"
          using h_mem
          by simp

        have coordinate:
          "?E (rat_unit_coordinate j) h
           =
           brc_x_from_y_minus a b c d w
             (rat_unit_coordinate j) $ (h)"
          using h_bound
          unfolding brc_extended_x_from_y_minus_def
          by simp

        show
          "of_int (N $$ (h,r)) *
             ?E (rat_unit_coordinate j) h
           =
           of_int (N $$ (h,r)) *
             brc_x_from_y_minus a b c d w
               (rat_unit_coordinate j) $ (h)"
          using coordinate
          by simp
      qed
    qed

    show
      "y j *
       (\<Sum>h\<in>{0..<\<v>}.
          of_int (N $$ (h,r)) *
          ?E (rat_unit_coordinate j) h)
       =
       y j *
       brc_L
         (brc_x_from_y_minus a b c d w
           (rat_unit_coordinate j)) r"
      using inner
      by simp
  qed

  also have
    "... =
     (\<Sum>j\<in>{0..<\<v> + 1}.
        brc_minus_coeff a b c d w r j *
        y j)"
    using r_bound

    by (intro sum.cong) (auto simp: mult.commute)

  also have
    "... =
     rat_linear_form (\<v> + 1)
       (brc_minus_coeff a b c d w r)
       y"
    unfolding rat_linear_form_def
    by simp

  finally show ?thesis .
qed

end

end
