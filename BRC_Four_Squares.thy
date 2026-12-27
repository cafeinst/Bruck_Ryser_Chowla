(* Title: BRC_Four_Squares
   Author: Craig Alan Feinstein
*)

theory BRC_Four_Squares
  imports BRC_Quadratic_Forms
begin

section \<open>The four-square change of variables\<close>

text \<open>
The following maps are the rational change of coordinates associated with
Euler's four-square identity.  The forward map multiplies a four-vector by
the quaternionic matrix determined by @{term "(a,b,c,d)"}; the inverse map
uses its transpose and divides by @{term "a^2 + b^2 + c^2 + d^2"}.
Consequently the squared norm is multiplied by that sum of four squares.
Only the inverse requires a nonzero coefficient norm.
\<close>

fun y_of :: "((nat \<times> nat \<times> nat \<times> nat) \<times>
             (rat \<times> rat \<times> rat \<times> rat)) \<Rightarrow>
                  (rat \<times> rat \<times> rat \<times> rat)" where
  "y_of((a, b, c, d),(x0, x1, x2, x3)) =
   (of_nat a * x0 + of_nat b * x1 + of_nat c * x2 + of_nat d * x3,
    - of_nat b * x0 + of_nat a * x1 - of_nat d * x2 + of_nat c * x3,
    - of_nat c * x0 + of_nat d * x1 + of_nat a * x2 - of_nat b * x3,
    - of_nat d * x0 - of_nat c * x1 + of_nat b * x2 + of_nat a * x3)"

fun y_inv_of ::
  "((nat \<times> nat \<times> nat \<times> nat) \<times>
    (rat \<times> rat \<times> rat \<times> rat)) \<Rightarrow>
   (rat \<times> rat \<times> rat \<times> rat)"
where
  "y_inv_of ((a, b, c, d), (y0, y1, y2, y3)) =
   (((of_nat a)*y0 - (of_nat b)*y1 - (of_nat c)*y2 - (of_nat d)*y3) /
      of_nat (a^2 + b^2 + c^2 + d^2),
    ((of_nat b)*y0 + (of_nat a)*y1 + (of_nat d)*y2 - (of_nat c)*y3) /
      of_nat (a^2 + b^2 + c^2 + d^2),
    ((of_nat c)*y0 + (of_nat a)*y2 + (of_nat b)*y3 - (of_nat d)*y1) /
      of_nat (a^2 + b^2 + c^2 + d^2),
    ((of_nat d)*y0 + (of_nat c)*y1 + (of_nat a)*y3 - (of_nat b)*y2) /
      of_nat (a^2 + b^2 + c^2 + d^2))"

text \<open>
Provided that the sum of the four coefficient squares is nonzero, the
inverse transformation is a right inverse of the forward four-square
transformation.  This allows coordinates introduced by the four-square
change of variables to be converted back into the original variables.
\<close>

lemma four_square_transform_inverse:
  fixes a b c d :: nat
  fixes y0 y1 y2 y3 :: rat
  assumes nz: "a^2 + b^2 + c^2 + d^2 \<noteq> 0"
  shows
    "y_of ((a, b, c, d),
       y_inv_of ((a, b, c, d), (y0, y1, y2, y3))) =
     (y0, y1, y2, y3)"
proof -
  have cast_nz:
    "(of_nat (a^2 + b^2 + c^2 + d^2) :: rat) \<noteq> 0"
    using nz
    by (simp only: of_nat_0_eq_iff)

  have denominator_eq:
    "rat_of_nat a * rat_of_nat a +
       (rat_of_nat b * rat_of_nat b +
        (rat_of_nat c * rat_of_nat c +
         rat_of_nat d * rat_of_nat d)) =
     (of_nat (a^2 + b^2 + c^2 + d^2) :: rat)"
    by (simp only:
          of_nat_add
          of_nat_mult
          power2_eq_square
          add.assoc)

  have denominator_nz:
    "rat_of_nat a * rat_of_nat a +
       (rat_of_nat b * rat_of_nat b +
        (rat_of_nat c * rat_of_nat c +
         rat_of_nat d * rat_of_nat d)) \<noteq> 0"
    using cast_nz denominator_eq
    by simp

  show ?thesis
    using denominator_nz
    by (simp add:
          add_divide_distrib [symmetric]
          diff_divide_distrib [symmetric]
          power2_eq_square
          algebra_simps;
        simp add: distrib_left [symmetric])
qed

text \<open>
The forward four-square transformation multiplies the squared norm of
a four-coordinate vector by the sum of the four coefficient squares.
This is the algebraic identity that permits the coordinates of the
quadratic form to be processed in blocks of four.
\<close>

lemma four_square_norm_identity:
  fixes a b c d :: nat
  fixes x0 x1 x2 x3 :: rat
  assumes n_def: "n = a^2 + b^2 + c^2 + d^2"
  shows
    "(fst (y_of ((a,b,c,d),(x0,x1,x2,x3))))^2 +
     (fst (snd (y_of ((a,b,c,d),(x0,x1,x2,x3)))))^2 +
     (fst (snd (snd (y_of ((a,b,c,d),(x0,x1,x2,x3))))))^2 +
     (snd (snd (snd (y_of ((a,b,c,d),(x0,x1,x2,x3))))))^2
     =
     of_nat n * (x0^2 + x1^2 + x2^2 + x3^2)"
  unfolding n_def
  by (simp add: algebra_simps power2_eq_square)

subsection \<open>Sums over blocks of four\<close>

text \<open>Grouping consecutive terms uses only addition. The same partition
applies to the original vector and to the reconstructed coordinates.\<close>

lemma sum_four_blocks:
  fixes f :: "nat \<Rightarrow> 'a::comm_monoid_add"
  shows
    "(\<Sum>i\<in>{0..<4*w}. f i)
     =
     (\<Sum>h\<in>{0..<w}.
       (f (4*h) + f (4*h+1) + f (4*h+2) + f (4*h+3)))"
proof (induction w)
  case 0
  then show ?case
    by simp
next
  case (Suc w)

  have split:
    "{0..<4 * Suc w} =
     {0..<4*w} \<union> {4*w, 4*w+1, 4*w+2, 4*w+3}"
    by auto

  have disj:
    "{0..<4*w} \<inter> {4*w, 4*w+1, 4*w+2, 4*w+3} = {}"
    by auto

  show ?case
    unfolding split
    using disj Suc.IH
    by (simp add: sum.union_disjoint algebra_simps)
qed

definition y_block_sqsum ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   rat vec \<Rightarrow> nat \<Rightarrow> rat"
where
  "y_block_sqsum a b c d x h =
     (case y_of ((a,b,c,d),
        (x $ (4*h),
         x $ (4*h + 1),
         x $ (4*h + 2),
         x $ (4*h + 3)))
      of (y0,y1,y2,y3) \<Rightarrow>
         y0^2 + y1^2 + y2^2 + y3^2)"

abbreviation y_blocks_sqsum :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rat vec \<Rightarrow> nat \<Rightarrow> rat" where
  "y_blocks_sqsum a b c d x w \<equiv>
     (\<Sum>h\<in>{0..<w}. y_block_sqsum a b c d x h)"

text \<open>Each complete block contributes its original squared norm multiplied
by the same factor n. No assumption about a design is needed here.\<close>

lemma four_square_blocks:
  fixes x :: "rat vec"
  assumes norm: "n = a^2 + b^2 + c^2 + d^2"
  shows "of_nat n * (\<Sum>i\<in>{0..<4*w}. (x $ i)^2) =
         y_blocks_sqsum a b c d x w"
proof -
  have block:
    "of_nat n * ((x $ (4*h))^2 + (x $ (4*h+1))^2 +
                 (x $ (4*h+2))^2 + (x $ (4*h+3))^2) =
     y_block_sqsum a b c d x h" for h
    unfolding y_block_sqsum_def norm
    by (simp add: algebra_simps power2_eq_square)
  show ?thesis
    unfolding sum_four_blocks[where w=w and f="\<lambda>i. (x $ i)^2"]
    by (simp only: sum_distrib_left block)
qed

subsection \<open>Appending a coordinate\<close>

lemma sum_vec_append_coordinate:
  fixes x :: "'a vec" and f :: "'a \<Rightarrow> 'b::comm_monoid_add"
  shows "(\<Sum>i\<in>{0..<n+1}.
            f (vec (n+1) (\<lambda>j. if j < n then x $ j else z) $ i)) =
         (\<Sum>i\<in>{0..<n}. f (x $ i)) + f z"
proof -
  let ?u = "vec (n+1) (\<lambda>j. if j < n then x $ j else z)"
  have initial_sum: "(\<Sum>i\<in>{0..<n}. f (?u $ i)) = (\<Sum>i\<in>{0..<n}. f (x $ i))"
    by (intro sum.cong) auto
  have last: "?u $ n = z" by simp
  have "(\<Sum>i\<in>{0..<n+1}. f (?u $ i)) =
        (\<Sum>i\<in>{0..<n}. f (?u $ i)) + f (?u $ n)"
    by (simp add: sum.atLeastLessThan_Suc)
  also have "... = (\<Sum>i\<in>{0..<n}. f (x $ i)) + f z"
    by (simp only: initial_sum last)
  finally show ?thesis .
qed

subsection \<open>The two possible odd orders\<close>

lemma brc_v_eq_4w_plus_1:
  fixes n :: nat
  assumes "n mod 4 = 1"
  shows "\<exists>w. n = 4 * w + 1"
  using assms by presburger

lemma brc_v_eq_4w_minus_1:
  fixes n :: nat
  assumes "n mod 4 = 3"
  shows "\<exists>w. 0 < w \<and> n = 4 * w - 1"
  using assms by presburger

subsection \<open>Applying the block identity to the incidence forms\<close>

context ordered_sym_bibd
begin

text \<open>Both cases use the coordinate sum and the linear forms given by
the columns of the incidence matrix.\<close>

definition t_of :: "rat vec \<Rightarrow> rat" where
  "t_of x = (\<Sum>j\<in>{0..<\<v>}. x $ (j))"

definition brc_L :: "rat vec \<Rightarrow> nat \<Rightarrow> rat" where
  "brc_L x i =
     (\<Sum>h\<in>{0..<\<v>}. of_int (N $$ (h,i)) * x $ (h))"

text \<open>For order 4w + 1, the last coordinate lies outside the w blocks.
Its square retains the original factor.\<close>

lemma brc_x_equation_in_linear_forms:
  fixes x :: "rat vec"
  assumes v_form: "\<v> = 4 * w + 1"
    and abcd: "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows "(\<Sum>i\<in>{0..<\<v>}. (brc_L x i)^2) =
         of_nat \<Lambda> * (t_of x)^2 + y_blocks_sqsum a b c d x w +
         of_nat (\<k> - \<Lambda>) * (x $ (4*w))^2"
proof -
  have split: "(\<Sum>j\<in>{0..<\<v>}. (x $ j)^2) =
               (\<Sum>j\<in>{0..<4*w}. (x $ j)^2) + (x $ (4*w))^2"
    by (simp add: v_form sum.atLeastLessThan_Suc)
  have "(\<Sum>i\<in>{0..<\<v>}. (brc_L x i)^2) =
        of_nat \<Lambda> * (t_of x)^2 + of_nat (\<k> - \<Lambda>) * (\<Sum>j\<in>{0..<\<v>}. (x $ j)^2)"
    unfolding brc_L_def t_of_def
    using brc_x_equation[of x] by simp
  also have "... = of_nat \<Lambda> * (t_of x)^2 + y_blocks_sqsum a b c d x w +
                   of_nat (\<k> - \<Lambda>) * (x $ (4*w))^2"
    by (simp only: split distrib_left add.assoc
          four_square_blocks[OF abcd, where x=x and w=w])
  finally show ?thesis .
qed

text \<open>For order 4w - 1, append one coordinate to complete the last block.
Its square occurs on the incidence side of the resulting equation.\<close>

definition brc_extend_x :: "rat vec \<Rightarrow> rat \<Rightarrow> rat vec" where
  "brc_extend_x x xv1 =
     vec (\<v> + 1)
       (\<lambda>i. if i < \<v> then x $ (i) else xv1)"

lemma brc_x_equation_minus_transformed:
  fixes x :: "rat vec" and xv1 :: rat
  assumes v_form: "\<v> = 4 * w - 1" and w_pos: "0 < w"
    and four_sq: "\<k> - \<Lambda> = a^2 + b^2 + c^2 + d^2"
  shows "(\<Sum>i\<in>{0..<\<v>}. (brc_L x i)^2) + of_nat (\<k> - \<Lambda>) * xv1^2 =
         of_nat \<Lambda> * (t_of x)^2 +
         y_blocks_sqsum a b c d (brc_extend_x x xv1) w"
proof -
  have size: "4*w = \<v> + 1" using v_form w_pos by simp
  have ext: "(\<Sum>i\<in>{0..<4*w}. (brc_extend_x x xv1 $ i)^2) =
             (\<Sum>i\<in>{0..<\<v>}. (x $ i)^2) + xv1^2"
    unfolding size brc_extend_x_def
    by (rule sum_vec_append_coordinate[where f="\<lambda>r::rat. r^2"])
  have blocks: "of_nat (\<k> - \<Lambda>) * ((\<Sum>i\<in>{0..<\<v>}. (x $ i)^2) + xv1^2) =
                y_blocks_sqsum a b c d (brc_extend_x x xv1) w"
    using four_square_blocks[OF four_sq, where x="brc_extend_x x xv1" and w=w]
    by (simp only: ext)
  have "(\<Sum>i\<in>{0..<\<v>}. (brc_L x i)^2) =
        of_nat \<Lambda> * (t_of x)^2 + of_nat (\<k> - \<Lambda>) * (\<Sum>i\<in>{0..<\<v>}. (x $ i)^2)"
    unfolding brc_L_def t_of_def
    using brc_x_equation[of x] by simp
  then show ?thesis
    by (simp only: blocks[symmetric] distrib_left add.assoc)
qed

end

end
