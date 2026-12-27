(* Title: BRC_Elimination_Step
   Author: Craig Alan Feinstein
*)

theory BRC_Elimination_Step
  imports BRC_Substitution
begin

section \<open>Preserving the weighted identity under substitution\<close>

definition rat_zero_prefix ::
  "nat \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_zero_prefix q y =
     (\<lambda>j. if j < q then 0 else y j)"

lemma rat_zero_prefix_below:
  assumes j_lt:
    "j < q"
  shows
    "rat_zero_prefix q y j = 0"
  using j_lt
  unfolding rat_zero_prefix_def
  by simp

lemma rat_zero_prefix_from:
  assumes q_le:
    "q \<le> j"
  shows
    "rat_zero_prefix q y j = y j"
  using q_le
  unfolding rat_zero_prefix_def
  by simp

lemma rat_linear_form_zero_prefix:
  fixes c :: "nat \<Rightarrow> rat"
  assumes coefficients_zero:
    "\<And>j. j < q \<Longrightarrow> c j = 0"
  shows
    "rat_linear_form n c
       (rat_zero_prefix q y)
     =
     rat_linear_form n c y"
proof -
  show ?thesis
    unfolding rat_linear_form_def
  proof (rule sum.cong)
    show "{0..<n} = {0..<n}"
      by simp
  next
    fix j
    assume j_mem:
      "j \<in> {0..<n}"

    show
      "c j * rat_zero_prefix q y j
       =
       c j * y j"
    proof (cases "j < q")
      case True

      have cj:
        "c j = 0"
        using coefficients_zero[OF True] .

      show ?thesis
        using cj
        by simp
    next
      case False

      have q_le:
        "q \<le> j"
        using False
        by simp

      have coordinate:
        "rat_zero_prefix q y j = y j"
        using rat_zero_prefix_from[OF q_le] .

      show ?thesis
        using coordinate
        by simp
    qed
  qed
qed

lemma rat_match_substitution_preserves_zero_prefix:
  assumes q_bound:
    "q < n"
  shows
    "rat_zero_prefix q
       (rat_match_substitution
          n q c (rat_zero_prefix q y))
     =
     rat_match_substitution
       n q c (rat_zero_prefix q y)"
proof
  fix j

  show
    "rat_zero_prefix q
       (rat_match_substitution
          n q c (rat_zero_prefix q y)) j
     =
     rat_match_substitution
       n q c (rat_zero_prefix q y) j"
  proof (cases "j < q")
    case True

    have jq:
      "j \<noteq> q"
      using True
      by simp

    have input_zero:
      "rat_zero_prefix q y j = 0"
      using rat_zero_prefix_below[OF True] .

    have substituted_zero:
      "rat_match_substitution
         n q c (rat_zero_prefix q y) j = 0"
      using jq input_zero
      unfolding rat_match_substitution_def
      by simp

    show ?thesis
      using True substituted_zero
      unfolding rat_zero_prefix_def
      by simp
  next
    case False

    have q_le:
      "q \<le> j"
      using False
      by simp

    show ?thesis
      using q_le
      unfolding rat_zero_prefix_def
      by simp
  qed
qed

lemma rat_zero_coordinate_zero_prefix_Suc:
  "rat_zero_coordinate q
     (rat_zero_prefix (Suc q) y)
   =
   rat_zero_prefix (Suc q) y"
proof
  fix j

  show
    "rat_zero_coordinate q
       (rat_zero_prefix (Suc q) y) j
     =
     rat_zero_prefix (Suc q) y j"
  proof (cases "j = q")
    case True

    have q_lt:
      "q < Suc q"
      by simp

    have prefix_zero:
      "rat_zero_prefix (Suc q) y q = 0"
      using rat_zero_prefix_below[OF q_lt] .

    show ?thesis
      using True prefix_zero
      unfolding rat_zero_coordinate_def
      by simp
  next
    case False

    show ?thesis
      using False
      unfolding rat_zero_coordinate_def
      by simp
  qed
qed

lemma rat_zero_prefix_nested:
  assumes q_le:
    "q \<le> s"
  shows
    "rat_zero_prefix q
       (rat_zero_prefix s y)
     =
     rat_zero_prefix s y"
proof
  fix j

  show
    "rat_zero_prefix q
       (rat_zero_prefix s y) j
     =
     rat_zero_prefix s y j"
  proof (cases "j < q")
    case True

    have j_lt_s:
      "j < s"
      using True q_le
      by simp

    have inner_zero:
      "rat_zero_prefix s y j = 0"
      using rat_zero_prefix_below[OF j_lt_s] .

    show ?thesis
      using True inner_zero
      unfolding rat_zero_prefix_def
      by simp
  next
    case False

    have q_le_j:
      "q \<le> j"
      using False
      by simp

    show ?thesis
      using q_le_j
      unfolding rat_zero_prefix_def
      by simp
  qed
qed

definition rat_weighted_linear_squares_from ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow>
   (nat \<Rightarrow> nat \<Rightarrow> rat) \<Rightarrow>
   (nat \<Rightarrow> rat) \<Rightarrow> rat" where
  "rat_weighted_linear_squares_from n q m W C y =
     (\<Sum>r\<in>{q..<m}.
        W r * (rat_linear_form n (C r) y)^2)"

lemma rat_weighted_linear_squares_from_split:
  assumes q_lt:
    "q < m"
  shows
    "rat_weighted_linear_squares_from n q m W C y
     =
     W q * (rat_linear_form n (C q) y)^2 +
     rat_weighted_linear_squares_from
       n (Suc q) m W C y"
proof -
  have interval:
    "{q..<m} = insert q {Suc q..<m}"
    using q_lt
    by auto

  have q_not_mem:
    "q \<notin> {Suc q..<m}"
    by simp

  show ?thesis
    unfolding rat_weighted_linear_squares_from_def
    using interval q_not_mem
    by simp
qed

lemma rat_weighted_linear_squares_from_match:
  assumes i_bound:
    "i < n"
  shows
    "rat_weighted_linear_squares_from n q m W C
       (rat_match_substitution n i c y)
     =
     rat_weighted_linear_squares_from n q m W
       (\<lambda>r.
          rat_match_pullback_coeff
            n i c (C r))
       y"
proof -
  show ?thesis
    unfolding rat_weighted_linear_squares_from_def
  proof (rule sum.cong)
    show "{q..<m} = {q..<m}"
      by simp
  next
    fix r
    assume r_mem:
      "r \<in> {q..<m}"

    have form:
      "rat_linear_form n (C r)
         (rat_match_substitution n i c y)
       =
       rat_linear_form n
         (rat_match_pullback_coeff
           n i c (C r))
         y"
      using rat_linear_form_match_substitution[
        where n = n
          and i = i
          and c = c
          and e = "C r"
          and y = y,
        OF i_bound]
      .

    show
      "W r *
       (rat_linear_form n (C r)
          (rat_match_substitution n i c y))^2
       =
       W r *
       (rat_linear_form n
          (rat_match_pullback_coeff
            n i c (C r))
          y)^2"
      using form
      by simp
  qed
qed

lemma rat_weighted_sum_elimination_zero_prefix:
  "rat_weighted_linear_squares_from
     n q m W
     (rat_elimination_coeffs n q C)
     (rat_zero_prefix q y)
   =
   rat_weighted_linear_squares_from
     n q m W
     (rat_elimination_coeffs n q C)
     y"
proof -
  show ?thesis
    unfolding rat_weighted_linear_squares_from_def
  proof (rule sum.cong)
    show "{q..<m} = {q..<m}"
      by simp
  next
    fix r
    assume r_mem:
      "r \<in> {q..<m}"

    have form:
      "rat_linear_form n
         (rat_elimination_coeffs n q C r)
         (rat_zero_prefix q y)
       =
       rat_linear_form n
         (rat_elimination_coeffs n q C r)
         y"
    proof (rule rat_linear_form_zero_prefix)
      fix j
      assume j_lt:
        "j < q"

      show
        "rat_elimination_coeffs n q C r j = 0"
        using rat_elimination_coeffs_previous_zero[
          where n = n
            and q = q
            and C = C
            and r = r
            and j = j,
          OF j_lt]
        .
    qed

    show
      "W r *
       (rat_linear_form n
          (rat_elimination_coeffs n q C r)
          (rat_zero_prefix q y))^2
       =
       W r *
       (rat_linear_form n
          (rat_elimination_coeffs n q C r)
          y)^2"
      using form
      by simp
  qed
qed

text \<open>
This is the single-step invariant for rational elimination.  Assuming
that the first q coordinates have already been eliminated, the matching
substitution cancels coordinate q, preserves the earlier zero prefix,
and rewrites the weighted sum of squared linear forms as the same
diagonal quadratic form.  Iterating this step leaves only the terminal
linear forms.
\<close>

lemma rat_weighted_elimination_stage_step:
  fixes W :: "nat \<Rightarrow> rat"
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d :: "nat \<Rightarrow> rat"
  assumes q_lt_m:
    "q < m"
  assumes q_lt_n:
    "q < n"
  assumes weight_one:
    "W q = 1"
  assumes unit:
    "d q = 1"
  assumes stage:
    "\<And>x.
       rat_weighted_linear_squares_from
         n q m W
         (rat_elimination_coeffs n q C) x
       =
       rat_diagonal_form n d
         (rat_zero_prefix q x)"
  shows
    "\<And>y.
       rat_weighted_linear_squares_from
         n (Suc q) m W
         (rat_elimination_coeffs n (Suc q) C) y
       =
       rat_diagonal_form n d
         (rat_zero_prefix (Suc q) y)"
proof -
  fix y

  let ?D =
    "rat_elimination_coeffs n q C"

  let ?p =
    "?D q"

  let ?u =
    "rat_zero_prefix (Suc q) y"

  let ?z =
    "rat_match_substitution n q ?p ?u"

  have u_prefix:
    "rat_zero_prefix q ?u = ?u"
    using rat_zero_prefix_nested[
      where q = q
        and s = "Suc q"
        and y = y]
    by simp

  have z_prefix:
    "rat_zero_prefix q ?z = ?z"
  proof -
    have preserved:
      "rat_zero_prefix q
         (rat_match_substitution
            n q ?p (rat_zero_prefix q ?u))
       =
       rat_match_substitution
         n q ?p (rat_zero_prefix q ?u)"
      using rat_match_substitution_preserves_zero_prefix[
        where n = n
          and q = q
          and c = ?p
          and y = ?u,
        OF q_lt_n]
      .

    show ?thesis
      using preserved u_prefix
      by simp
  qed

  have stage_z:
    "rat_weighted_linear_squares_from
       n q m W ?D ?z
     =
     rat_diagonal_form n d ?z"
    using stage[of ?z] z_prefix
    by simp

  have split:
    "rat_weighted_linear_squares_from
       n q m W ?D ?z
     =
     (rat_linear_form n ?p ?z)^2 +
     rat_weighted_linear_squares_from
       n (Suc q) m W ?D ?z"
  proof -
    have raw:
      "rat_weighted_linear_squares_from
         n q m W ?D ?z
       =
       W q * (rat_linear_form n (?D q) ?z)^2 +
       rat_weighted_linear_squares_from
         n (Suc q) m W ?D ?z"
      using rat_weighted_linear_squares_from_split[
        where n = n
          and q = q
          and m = m
          and W = W
          and C = ?D
          and y = ?z,
        OF q_lt_m]
      .

    show ?thesis
      using raw weight_one
      by simp
  qed

  have remaining:
    "rat_weighted_linear_squares_from
       n (Suc q) m W ?D ?z
     =
     rat_diagonal_form n d ?z -
     (rat_linear_form n ?p ?z)^2"
    using stage_z split
    by linarith

  have cancellation:
    "rat_diagonal_form n d ?z -
       (rat_linear_form n ?p ?z)^2
     =
     (\<Sum>j\<in>{0..<n} - {q}.
        d j * (?u j)^2)"
    using rat_match_substitution_cancels_coordinate[
      where n = n
        and i = q
        and c = ?p
        and d = d
        and y = ?u,
      OF q_lt_n unit]
    .

  have diagonal_u:
    "rat_diagonal_form n d ?u
     =
     (\<Sum>j\<in>{0..<n} - {q}.
        d j * (?u j)^2)"
  proof -
    have zeroed:
      "rat_zero_coordinate q ?u = ?u"
      using rat_zero_coordinate_zero_prefix_Suc[
        where q = q and y = y]
      .

    have diagonal:
      "rat_diagonal_form n d
         (rat_zero_coordinate q ?u)
       =
       (\<Sum>j\<in>{0..<n} - {q}.
          d j * (?u j)^2)"
      using rat_diagonal_form_zero_coordinate[
        where n = n
          and i = q
          and d = d
          and y = ?u,
        OF q_lt_n]
      .

    show ?thesis
      using zeroed diagonal
      by simp
  qed

  have transformed:
    "rat_weighted_linear_squares_from
       n (Suc q) m W ?D ?z
     =
     rat_weighted_linear_squares_from
       n (Suc q) m W
       (rat_elimination_coeffs n (Suc q) C)
       ?u"
    using rat_weighted_linear_squares_from_match[
      where n = n
        and q = "Suc q"
        and m = m
        and W = W
        and i = q
        and c = ?p
        and C = ?D
        and y = ?u,
      OF q_lt_n]
    by (simp add: rat_elimination_update_def)

  have at_u:
    "rat_weighted_linear_squares_from
       n (Suc q) m W
       (rat_elimination_coeffs n (Suc q) C)
       ?u
     =
     rat_diagonal_form n d ?u"
    using remaining cancellation diagonal_u transformed
    by simp

  have remove_prefix:
    "rat_weighted_linear_squares_from
       n (Suc q) m W
       (rat_elimination_coeffs n (Suc q) C)
       ?u
     =
     rat_weighted_linear_squares_from
       n (Suc q) m W
       (rat_elimination_coeffs n (Suc q) C)
       y"
    using rat_weighted_sum_elimination_zero_prefix[
      where n = n
        and q = "Suc q"
        and m = m
        and W = W
        and C = C
        and y = y]
    .

  show
    "rat_weighted_linear_squares_from
       n (Suc q) m W
       (rat_elimination_coeffs n (Suc q) C) y
     =
     rat_diagonal_form n d
       (rat_zero_prefix (Suc q) y)"
    using at_u remove_prefix
    by simp
qed

end
