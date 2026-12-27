(* Title: BRC_Substitution
   Author: Craig Alan Feinstein
*)

theory BRC_Substitution
  imports Complex_Main
begin

section \<open>Rational elimination of linear squares\<close>

text \<open>
This section isolates the algebraic elimination used in both odd-order
cases. At one stage a square of a linear form is matched against one
diagonal coordinate. The substitution cancels that coordinate, updates
the coefficients of all remaining linear forms, and leaves the previously
eliminated prefix equal to zero. Iteration reduces the quadratic identity
to its final two coordinates while preserving a nontrivial zero.  This is
the rational-elimination step in the proof of Stinson, Theorem 2.19.
\<close>

definition brc_match_y :: "rat \<Rightarrow> rat \<Rightarrow> rat" where
  "brc_match_y A R =
     (if A = 1 then -R / 2 else R / (1 - A))"

lemma brc_match_y_square:
  "(A * brc_match_y A R + R)^2 =
   (brc_match_y A R)^2"
proof (cases "A = 1")
  case True

  then show ?thesis
    unfolding brc_match_y_def
    by (simp add: power2_eq_square algebra_simps)
next
  case False

  have nz:
    "1 - A \<noteq> 0"
    using False
    by simp

  have linear:
    "A * brc_match_y A R + R =
     brc_match_y A R"
  proof -
    have
      "A * (R / (1 - A)) + R =
       (A * R + R * (1 - A)) / (1 - A)"
      using nz
      by (simp add: divide_simps)

    also have
      "... = R / (1 - A)"
      by (simp add: algebra_simps)

    finally show ?thesis
      using False
      unfolding brc_match_y_def
      by simp
  qed

  show ?thesis
    using linear
    by simp
qed

definition brc_match_coeff :: "rat \<Rightarrow> rat \<Rightarrow> rat" where
  "brc_match_coeff A B =
     (if A = 1 then -B / 2 else B / (1 - A))"

definition rat_vec_zero ::
  "nat \<Rightarrow> rat" where
  "rat_vec_zero i = 0"

definition rat_diagonal_form ::
  "nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat" where
  "rat_diagonal_form n c x =
     (\<Sum>i\<in>{0..<n}. c i * (x i)^2)"

definition rat_linear_form ::
  "nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat" where
  "rat_linear_form n c y =
     (\<Sum>j\<in>{0..<n}. c j * y j)"

definition rat_linear_rest ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> rat" where
  "rat_linear_rest n i c y =
     (\<Sum>j\<in>{0..<n} - {i}. c j * y j)"

definition rat_match_substitution ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_match_substitution n i c y =
     (\<lambda>j.
        if j = i then
          brc_match_y
            (c i)
            (rat_linear_rest n i c y)
        else
          y j)"

lemma rat_linear_form_split:
  assumes i_bound:
    "i < n"
  shows
    "rat_linear_form n c y
     =
     c i * y i +
     rat_linear_rest n i c y"
proof -
  have i_mem:
    "i \<in> {0..<n}"
    using i_bound
    by simp

  have finite:
    "finite {0..<n}"
    by simp

  have split:
    "(\<Sum>j\<in>{0..<n}. c j * y j)
     =
     c i * y i +
     (\<Sum>j\<in>{0..<n} - {i}. c j * y j)"
    using sum.remove[OF finite i_mem,
      of "\<lambda>j. c j * y j"]
    by simp

  show ?thesis
    unfolding rat_linear_form_def
      rat_linear_rest_def
    using split
    by simp
qed

lemma rat_linear_rest_match_substitution:
  "rat_linear_rest n i c
      (rat_match_substitution n i c y)
   =
   rat_linear_rest n i c y"
proof -
  show ?thesis
    unfolding rat_linear_rest_def
      rat_match_substitution_def
    by (intro sum.cong) auto
qed

lemma rat_match_substitution_at:
  "rat_match_substitution n i c y i
   =
   brc_match_y
     (c i)
     (rat_linear_rest n i c y)"
  unfolding rat_match_substitution_def
  by simp

lemma rat_linear_form_match_square:
  assumes i_bound:
    "i < n"
  shows
    "(rat_linear_form n c
       (rat_match_substitution n i c y))^2
     =
     (rat_match_substitution n i c y i)^2"
proof -
  let ?R =
    "rat_linear_rest n i c y"

  let ?z =
    "rat_match_substitution n i c y"

  have rest:
    "rat_linear_rest n i c ?z = ?R"
    using rat_linear_rest_match_substitution[
      of n i c y]
    .

  have coordinate:
    "?z i = brc_match_y (c i) ?R"
    using rat_match_substitution_at[
      of n i c y]
    .

  have split:
    "rat_linear_form n c ?z
     =
     c i * ?z i +
     rat_linear_rest n i c ?z"
    using rat_linear_form_split[
      OF i_bound,
      of c ?z]
    .

  have form:
    "rat_linear_form n c ?z
     =
     c i * brc_match_y (c i) ?R + ?R"
    using split coordinate rest
    by simp

  have matched:
    "(c i * brc_match_y (c i) ?R + ?R)^2
     =
     (brc_match_y (c i) ?R)^2"
    using brc_match_y_square[
      of "c i" ?R]
    .

  show ?thesis
    using form coordinate matched
    by simp
qed

lemma rat_diagonal_form_split:
  fixes c :: "nat \<Rightarrow> rat"
  assumes i_bound:
    "i < n"
  shows
    "rat_diagonal_form n c x
     =
     c i * (x i)^2 +
     (\<Sum>j\<in>{0..<n} - {i}.
        c j * (x j)^2)"
proof -
  have i_mem:
    "i \<in> {0..<n}"
    using i_bound
    by simp

  have finite:
    "finite {0..<n}"
    by simp

  have split:
    "(\<Sum>j\<in>{0..<n}. c j * (x j)^2)
     =
     c i * (x i)^2 +
     (\<Sum>j\<in>{0..<n} - {i}.
        c j * (x j)^2)"
    using sum.remove[OF finite i_mem,
      of "\<lambda>j. c j * (x j)^2"]
    by simp

  show ?thesis
    unfolding rat_diagonal_form_def
    using split
    by simp
qed

lemma rat_diagonal_rest_match_substitution:
  fixes d :: "nat \<Rightarrow> rat"
  shows
    "(\<Sum>j\<in>{0..<n} - {i}.
       d j *
       (rat_match_substitution n i c y j)^2)
     =
     (\<Sum>j\<in>{0..<n} - {i}.
       d j * (y j)^2)"
proof -
  show ?thesis
    apply (rule sum.cong)
     apply (rule refl)
    unfolding rat_match_substitution_def
    by auto
qed

lemma rat_match_substitution_cancels_coordinate:
  fixes c d :: "nat \<Rightarrow> rat"
  assumes i_bound:
    "i < n"
  assumes unit_coeff:
    "d i = 1"
  shows
    "rat_diagonal_form n d
       (rat_match_substitution n i c y)
     -
     (rat_linear_form n c
       (rat_match_substitution n i c y))^2
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        d j * (y j)^2)"
proof -
  let ?z =
    "rat_match_substitution n i c y"

  have diagonal:
    "rat_diagonal_form n d ?z
     =
     d i * (?z i)^2 +
     (\<Sum>j\<in>{0..<n} - {i}.
        d j * (?z j)^2)"
    using rat_diagonal_form_split[
      OF i_bound, of d ?z]
    .

  have square:
    "(rat_linear_form n c ?z)^2
     =
     (?z i)^2"
    using rat_linear_form_match_square[
      OF i_bound, of c y]
    .

  have rest:
    "(\<Sum>j\<in>{0..<n} - {i}.
       d j * (?z j)^2)
     =
     (\<Sum>j\<in>{0..<n} - {i}.
       d j * (y j)^2)"
    using rat_diagonal_rest_match_substitution[
      where n = n
        and i = i
        and d = d
        and c = c
        and y = y]
    .

  show ?thesis
    using diagonal square rest unit_coeff
    by simp
qed

definition rat_zero_coordinate ::
  "nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_zero_coordinate i y =
     (\<lambda>j. if j = i then 0 else y j)"

lemma rat_zero_coordinate_at:
  "rat_zero_coordinate i y i = 0"
  unfolding rat_zero_coordinate_def
  by simp

lemma rat_zero_coordinate_other:
  assumes ji:
    "j \<noteq> i"
  shows
    "rat_zero_coordinate i y j = y j"
  using ji
  unfolding rat_zero_coordinate_def
  by simp

lemma rat_diagonal_form_zero_coordinate:
  fixes d :: "nat \<Rightarrow> rat"
  assumes i_bound:
    "i < n"
  shows
    "rat_diagonal_form n d
       (rat_zero_coordinate i y)
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        d j * (y j)^2)"
proof -
  have split:
    "rat_diagonal_form n d
       (rat_zero_coordinate i y)
     =
     d i * (rat_zero_coordinate i y i)^2 +
     (\<Sum>j\<in>{0..<n} - {i}.
        d j *
        (rat_zero_coordinate i y j)^2)"
    using rat_diagonal_form_split[
      where n = n
        and i = i
        and c = d
        and x = "rat_zero_coordinate i y",
      OF i_bound]
    .

  have at_zero:
    "rat_zero_coordinate i y i = 0"
    using rat_zero_coordinate_at .

  have rest:
    "(\<Sum>j\<in>{0..<n} - {i}.
       d j * (rat_zero_coordinate i y j)^2)
     =
     (\<Sum>j\<in>{0..<n} - {i}.
       d j * (y j)^2)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
    using rat_zero_coordinate_other
      by auto
  qed

  show ?thesis
    using split at_zero rest
    by simp
qed

lemma brc_match_y_linear:
  "brc_match_y A (B * y)
   =
   brc_match_coeff A B * y"
  unfolding brc_match_y_def brc_match_coeff_def
  by (cases "A = 1"; simp add: algebra_simps)

lemma brc_match_y_add:
  "brc_match_y A (R + S)
   =
   brc_match_y A R + brc_match_y A S"
proof (cases "A = 1")
  case True

  show ?thesis
    unfolding brc_match_y_def
    using True
    by (simp; linarith)
next
  case False

  have nz:
    "1 - A \<noteq> 0"
    using False
    by simp

  show ?thesis
    unfolding brc_match_y_def
    using False nz
    by (simp add: add_divide_distrib)
qed

lemma brc_match_y_sum:
  assumes finite:
    "finite S"
  shows
    "brc_match_y A (\<Sum>j\<in>S. f j)
     =
     (\<Sum>j\<in>S. brc_match_y A (f j))"
  using finite
proof (induction S rule: finite_induct)
  case empty

  show ?case
    unfolding brc_match_y_def
    by simp
next
  case (insert j S)

  have add:
    "brc_match_y A
       (f j + (\<Sum>k\<in>S. f k))
     =
     brc_match_y A (f j) +
     brc_match_y A (\<Sum>k\<in>S. f k)"
    using brc_match_y_add[
      where A = A
        and R = "f j"
        and S = "\<Sum>k\<in>S. f k"]
    .

  show ?case
    using insert add
    by simp
qed

lemma rat_match_substitution_at_linear:
  "rat_match_substitution n i c y i
   =
   (\<Sum>j\<in>{0..<n} - {i}.
      brc_match_coeff (c i) (c j) * y j)"
proof -
  have at:
    "rat_match_substitution n i c y i
     =
     brc_match_y
       (c i)
       (rat_linear_rest n i c y)"
    using rat_match_substitution_at[
      where n = n
        and i = i
        and c = c
        and y = y]
    .

  have expanded:
    "brc_match_y
       (c i)
       (rat_linear_rest n i c y)
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        brc_match_y
          (c i)
          (c j * y j))"
  proof -
    show ?thesis
      unfolding rat_linear_rest_def
      using brc_match_y_sum[
        where A = "c i"
          and S = "{0..<n} - {i}"
          and f = "\<lambda>j. c j * y j"]
      by simp
  qed

  have linear:
    "(\<Sum>j\<in>{0..<n} - {i}.
       brc_match_y
         (c i)
         (c j * y j))
     =
     (\<Sum>j\<in>{0..<n} - {i}.
       brc_match_coeff (c i) (c j) * y j)"
  proof -
    show ?thesis
      apply (rule sum.cong)
       apply (rule refl)
      using brc_match_y_linear
      by simp
  qed

  show ?thesis
    using at expanded linear
    by simp
qed

definition rat_match_pullback_coeff ::
  "nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow>
   nat \<Rightarrow> rat" where
  "rat_match_pullback_coeff n i c e =
     (\<lambda>j.
        if j = i then
          0
        else
          e j +
          e i * brc_match_coeff (c i) (c j))"

lemma rat_linear_form_match_substitution:
  fixes c e :: "nat \<Rightarrow> rat"
  assumes i_bound:
    "i < n"
  shows
    "rat_linear_form n e
       (rat_match_substitution n i c y)
     =
     rat_linear_form n
       (rat_match_pullback_coeff n i c e)
       y"
proof -
  let ?z =
    "rat_match_substitution n i c y"

  let ?p =
    "rat_match_pullback_coeff n i c e"

  have split:
    "rat_linear_form n e ?z
     =
     e i * ?z i +
     rat_linear_rest n i e ?z"
    using rat_linear_form_split[
      where n = n
        and i = i
        and c = e
        and y = ?z,
      OF i_bound]
    .

  have rest:
    "rat_linear_rest n i e ?z
     =
     (\<Sum>j\<in>{0..<n} - {i}. e j * y j)"
  proof -
    show ?thesis
      unfolding rat_linear_rest_def
      apply (rule sum.cong)
       apply (rule refl)
      unfolding rat_match_substitution_def
      by auto
  qed

  have coordinate:
    "?z i
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        brc_match_coeff (c i) (c j) * y j)"
    using rat_match_substitution_at_linear[
      where n = n
        and i = i
        and c = c
        and y = y]
    .

  have left:
    "rat_linear_form n e ?z
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        (e j +
         e i * brc_match_coeff (c i) (c j)) *
        y j)"
    using split rest coordinate
    by (simp add: sum_distrib_left sum.distrib algebra_simps)

  have p_at:
    "?p i = 0"
    unfolding rat_match_pullback_coeff_def
    by simp

  have right:
    "rat_linear_form n ?p y
     =
     (\<Sum>j\<in>{0..<n} - {i}.
        (e j +
         e i * brc_match_coeff (c i) (c j)) *
        y j)"
  proof -
    have form_split:
      "rat_linear_form n ?p y
       =
       ?p i * y i +
       rat_linear_rest n i ?p y"
      using rat_linear_form_split[
        where n = n
          and i = i
          and c = ?p
          and y = y,
        OF i_bound]
      .

    have rest_expanded:
      "rat_linear_rest n i ?p y
       =
       (\<Sum>j\<in>{0..<n} - {i}.
          (e j +
           e i * brc_match_coeff (c i) (c j)) *
          y j)"
      unfolding rat_linear_rest_def
        rat_match_pullback_coeff_def
      by (intro sum.cong) auto

    show ?thesis
      using form_split rest_expanded p_at
      by simp
  qed

  show ?thesis
    using left right
    by simp
qed

definition rat_elimination_update ::
  "nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> nat \<Rightarrow> rat) \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_elimination_update n q C =
     (\<lambda>r.
        rat_match_pullback_coeff
          n q (C q) (C r))"

primrec rat_elimination_coeffs ::
  "nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> nat \<Rightarrow> rat) \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_elimination_coeffs n 0 C = C"
| "rat_elimination_coeffs n (Suc q) C =
     rat_elimination_update
       n q
       (rat_elimination_coeffs n q C)"

lemma brc_match_coeff_zero:
  "brc_match_coeff A 0 = 0"
  unfolding brc_match_coeff_def
  by simp

lemma rat_elimination_update_preserves_zero:
  assumes r_zero:
    "C r j = 0"
  assumes pivot_zero:
    "C q j = 0"
  shows
    "rat_elimination_update n q C r j = 0"
proof (cases "j = q")
  case True

  show ?thesis
    using True
    unfolding rat_elimination_update_def
      rat_match_pullback_coeff_def
    by simp
next
  case False

  have matched_zero:
    "brc_match_coeff (C q q) (C q j) = 0"
    using pivot_zero brc_match_coeff_zero
    by simp

  show ?thesis
    using False r_zero matched_zero
    unfolding rat_elimination_update_def
      rat_match_pullback_coeff_def
    by simp
qed

lemma rat_elimination_coeffs_previous_zero:
  fixes n q r j :: nat
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  assumes j_lt:
    "j < q"
  shows
    "rat_elimination_coeffs n q C r j = 0"
proof -
  have all_r:
    "\<forall>r. rat_elimination_coeffs n q C r j = 0"
    using j_lt
  proof (induction q)
    case 0

    then show ?case
      by simp
  next
    case (Suc q)

    show ?case
    proof
      fix r

      show
        "rat_elimination_coeffs n (Suc q) C r j = 0"
      proof (cases "j = q")
        case True

        show ?thesis
          using True
          by (simp add:
              rat_elimination_update_def
              rat_match_pullback_coeff_def)
      next
        case False

        have j_lt_q:
          "j < q"
          using Suc.prems False
          by simp

        have previous:
          "\<forall>s. rat_elimination_coeffs n q C s j = 0"
          using Suc.IH[OF j_lt_q] .

        have r_zero:
          "rat_elimination_coeffs n q C r j = 0"
          using previous
          by blast

        have pivot_zero:
          "rat_elimination_coeffs n q C q j = 0"
          using previous
          by blast

        have updated_zero:
          "rat_elimination_update
             n q
             (rat_elimination_coeffs n q C)
             r j
           =
           0"
          using rat_elimination_update_preserves_zero[
            where n = n
              and q = q
              and C = "rat_elimination_coeffs n q C"
              and r = r
              and j = j,
            OF r_zero pivot_zero]
          .

        show ?thesis
          using updated_zero
          by simp
      qed
    qed
  qed

  show ?thesis
    using all_r
    by blast
qed

end
