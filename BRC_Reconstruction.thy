(* Title: BRC_Reconstruction
   Author: Craig Alan Feinstein
*)

theory BRC_Reconstruction
  imports BRC_Four_Squares BRC_Elimination
begin

section \<open>Linear reconstruction from basis coordinates\<close>

text \<open>
The reconstruction maps are linear in their rational coordinates.
The following helper applies the library's additive finite-sum theorem
to maps whose additivity is stated pointwise.
\<close>

lemma rat_function_sum:
  fixes F :: "(nat \<Rightarrow> rat) \<Rightarrow> rat"
  assumes add: "\<And>x y. F (\<lambda>j. x j + y j) = F x + F y"
  shows "F (\<Sum>j\<in>S. f j) = (\<Sum>j\<in>S. F (f j))"
proof -
  have additive_F: "additive F"
    unfolding additive_def
  proof (intro allI)
    fix x y :: "nat \<Rightarrow> rat"
    have "x + y = (\<lambda>j. x j + y j)"
      by (rule ext, simp)
    then show "F (x + y) = F x + F y"
      using add[of x y] by simp
  qed
  show ?thesis
    using Modules.additive.sum[OF additive_F, of f S] .
qed

text \<open>
The following finite-basis expansion is elementary rational linear
algebra. It is stated outside the design locale and is used below only
to expand the design-specific reconstruction map.
\<close>

definition rat_basis_expansion ::
  "nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_basis_expansion n y =
     (\<lambda>t.
        \<Sum>j\<in>{0..<n}.
          y j * rat_unit_coordinate j t)"

lemma rat_basis_expansion_inside:
  assumes t_bound:
    "t < n"
  shows
    "rat_basis_expansion n y t = y t"
proof -
  have t_mem:
    "t \<in> {0..<n}"
    using t_bound
    by simp

  have
    "(\<Sum>j\<in>{0..<n}. y j * (if t = j then 1 else 0)) =
     (\<Sum>j\<in>{0..<n}. if j = t then y j else 0)"
    by (rule sum.cong) auto
  also have "... = y t"
    using t_mem
    by simp
  finally show ?thesis
    unfolding rat_basis_expansion_def rat_unit_coordinate_def
    .
qed

text \<open>
A linear map that depends only on the first n coordinates is determined
by its values on the n unit vectors. Both odd-order cases use this
same expansion; only their reconstruction maps and dimensions differ.
\<close>

lemma rat_function_linear_expansion:
  fixes F :: "(nat \<Rightarrow> rat) \<Rightarrow> rat"
  assumes add: "\<And>x z. F (\<lambda>j. x j + z j) = F x + F z"
    and scale: "\<And>r x. F (\<lambda>j. r * x j) = r * F x"
    and basis: "F y = F (rat_basis_expansion n y)"
  shows "F y = (\<Sum>j\<in>{0..<n}. y j * F (rat_unit_coordinate j))"
proof -
  have expansion:
    "rat_basis_expansion n y =
      (\<Sum>j\<in>{0..<n}. (\<lambda>t. y j * rat_unit_coordinate j t))"
    unfolding rat_basis_expansion_def
    by (rule ext; induction n; simp add: sum.atLeastLessThan_Suc)

  have "F y = F (rat_basis_expansion n y)"
    by (rule basis)
  also have "... = (\<Sum>j\<in>{0..<n}. F (\<lambda>t. y j * rat_unit_coordinate j t))"
    unfolding expansion
    by (rule rat_function_sum[
          where F = F
            and S = "{0..<n}"
            and f = "\<lambda>j. \<lambda>t. y j * rat_unit_coordinate j t",
          OF add])
  also have "... = (\<Sum>j\<in>{0..<n}. y j * F (rat_unit_coordinate j))"
    by (simp only: scale)
  finally show ?thesis .
qed

section \<open>Inverting one block of four coordinates\<close>

definition brc_inverse_y_block ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rat" where
  "brc_inverse_y_block a b c d y h j =
     (case y_inv_of
        ((a,b,c,d),
         (y (4*h),
          y (4*h+1),
          y (4*h+2),
          y (4*h+3)))
      of (t0,t1,t2,t3) \<Rightarrow>
        if j = 0 then t0
        else if j = 1 then t1
        else if j = 2 then t2
        else t3)"

lemma brc_inverse_y_block_tuple:
  "(brc_inverse_y_block a b c d y h 0,
    brc_inverse_y_block a b c d y h 1,
    brc_inverse_y_block a b c d y h 2,
    brc_inverse_y_block a b c d y h 3)
   =
   y_inv_of
     ((a,b,c,d),
      (y (4*h),
       y (4*h+1),
       y (4*h+2),
       y (4*h+3)))"
  unfolding brc_inverse_y_block_def
  by (cases
      "y_inv_of
        ((a,b,c,d),
         (y (4*h),
          y (4*h+1),
          y (4*h+2),
          y (4*h+3)))")
     simp

lemma brc_inverse_y_block_forward:
  assumes nz:
    "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_of
      ((a,b,c,d),
       (brc_inverse_y_block a b c d y h 0,
        brc_inverse_y_block a b c d y h 1,
        brc_inverse_y_block a b c d y h 2,
        brc_inverse_y_block a b c d y h 3))
     =
     (y (4*h),
      y (4*h+1),
      y (4*h+2),
      y (4*h+3))"
proof -
  have inverse:
    "y_of
      ((a,b,c,d),
       y_inv_of
        ((a,b,c,d),
         (y (4*h),
          y (4*h+1),
          y (4*h+2),
          y (4*h+3))))
     =
     (y (4*h),
      y (4*h+1),
      y (4*h+2),
      y (4*h+3))"
    using four_square_transform_inverse[
      OF nz,
      of "y (4*h)"
         "y (4*h+1)"
         "y (4*h+2)"
         "y (4*h+3)"]
    by simp

  show ?thesis
    using inverse brc_inverse_y_block_tuple[
      where a = a and b = b and c = c and d = d
        and y = y and h = h]
    by simp
qed

lemma brc_inverse_y_block_add:
  "brc_inverse_y_block a b c d
      (\<lambda>i. y i + z i) h j
   =
   brc_inverse_y_block a b c d y h j
   +
   brc_inverse_y_block a b c d z h j"
  unfolding brc_inverse_y_block_def
  apply (cases "j = 0")
   apply simp
   apply (subst add_divide_distrib[symmetric])
   apply (simp add: algebra_simps)
  apply (cases "j = 1")
   apply simp
   apply (subst add_divide_distrib[symmetric])
   apply (simp add: algebra_simps)
  apply (cases "j = 2")
   apply simp
   apply (subst add_divide_distrib[symmetric])
   apply (simp add: algebra_simps)
  apply simp
  apply (subst add_divide_distrib[symmetric])
  apply (simp add: algebra_simps)
  done

lemma brc_inverse_y_block_scale:
  "brc_inverse_y_block a b c d
      (\<lambda>i. u * y i) h j
   =
   u * brc_inverse_y_block a b c d y h j"
  unfolding brc_inverse_y_block_def
  by (auto simp:
      algebra_simps)

lemma brc_inverse_y_block_cong:
  assumes e0: "y (4*h) = z (4*h)"
  assumes e1: "y (4*h+1) = z (4*h+1)"
  assumes e2: "y (4*h+2) = z (4*h+2)"
  assumes e3: "y (4*h+3) = z (4*h+3)"
  shows
    "brc_inverse_y_block a b c d y h j
     =
     brc_inverse_y_block a b c d z h j"
  using e0 e1 e2 e3
  unfolding brc_inverse_y_block_def
  by simp

end
