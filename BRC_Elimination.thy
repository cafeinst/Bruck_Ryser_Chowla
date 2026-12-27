(* Title: BRC_Elimination
   Author: Craig Alan Feinstein
*)

theory BRC_Elimination
  imports BRC_Elimination_Step
begin

section \<open>Iteration and the terminal equation\<close>

text \<open>
Induction on the elimination stage now iterates the preceding one-step
invariant.  After q stages, the first q coordinates vanish, the
coefficient arrays record the accumulated substitutions, and the
weighted quadratic identity remains valid.
\<close>

lemma rat_weighted_elimination_iterate:
  fixes W :: "nat \<Rightarrow> rat"
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d :: "nat \<Rightarrow> rat"
  assumes Q_le_m:
    "Q \<le> m"
  assumes Q_le_n:
    "Q \<le> n"
  assumes weights:
    "\<And>q. q < Q \<Longrightarrow> W q = 1"
  assumes units:
    "\<And>q. q < Q \<Longrightarrow> d q = 1"
  assumes initial:
    "\<And>x.
       rat_weighted_linear_squares_from
         n 0 m W C x
       =
       rat_diagonal_form n d x"
  shows
    "\<And>y.
       rat_weighted_linear_squares_from
         n Q m W
         (rat_elimination_coeffs n Q C) y
       =
       rat_diagonal_form n d
         (rat_zero_prefix Q y)"
  using Q_le_m Q_le_n weights units
proof (induction Q)
  case 0

  fix y

  have initial_y:
    "rat_weighted_linear_squares_from
       n 0 m W C y
     =
     rat_diagonal_form n d y"
    using initial[of y] .

  show
    "rat_weighted_linear_squares_from
       n 0 m W
       (rat_elimination_coeffs n 0 C) y
     =
     rat_diagonal_form n d
       (rat_zero_prefix 0 y)"
    using initial_y
    unfolding rat_zero_prefix_def
    by simp
next
  case (Suc Q)

  have Q_le_m:
    "Q \<le> m"
    using Suc.prems(1)
    by simp

  have Q_le_n:
    "Q \<le> n"
    using Suc.prems(2)
    by simp

  have weights_Q:
    "\<And>q. q < Q \<Longrightarrow> W q = 1"
    using Suc.prems(3)
    by simp

  have units_Q:
    "\<And>q. q < Q \<Longrightarrow> d q = 1"
    using Suc.prems(4)
    by simp

  have stage_Q:
    "\<And>x.
       rat_weighted_linear_squares_from
         n Q m W
         (rat_elimination_coeffs n Q C) x
       =
       rat_diagonal_form n d
         (rat_zero_prefix Q x)"
    using Suc.IH[
      OF Q_le_m Q_le_n weights_Q units_Q]
    .

  have Q_lt_m:
    "Q < m"
    using Suc.prems(1)
    by simp

  have Q_lt_n:
    "Q < n"
    using Suc.prems(2)
    by simp

  have weight_Q:
    "W Q = 1"
    using Suc.prems(3)
    by simp

  have unit_Q:
    "d Q = 1"
    using Suc.prems(4)
    by simp

  show ?case
    using rat_weighted_elimination_stage_step[
      where n = n
        and q = Q
        and m = m
        and W = W
        and C = C
        and d = d,
      OF Q_lt_m Q_lt_n weight_Q unit_Q stage_Q]
    .
qed

lemma rat_weighted_terminal_two:
  assumes n_pos:
    "0 < n"
  shows
    "rat_weighted_linear_squares_from
       n (n - 1) (n + 1) W C y
     =
     W (n - 1) *
       (rat_linear_form n (C (n - 1)) y)^2
     +
     W n *
       (rat_linear_form n (C n) y)^2"
proof -
  obtain t where n_eq:
    "n = Suc t"
    using n_pos
    by (cases n) auto

  show ?thesis
    unfolding rat_weighted_linear_squares_from_def
    using n_eq
    by simp
qed

lemma rat_diagonal_form_zero_prefix_last:
  assumes n_pos:
    "0 < n"
  shows
    "rat_diagonal_form n d
       (rat_zero_prefix (n - 1) y)
     =
     d (n - 1) * (y (n - 1))^2"
proof -
  obtain t where n_eq:
    "n = Suc t"
    using n_pos
    by (cases n) auto

  show ?thesis
    unfolding rat_diagonal_form_def
      rat_zero_prefix_def
    using n_eq
    by simp
qed

definition rat_unit_coordinate ::
  "nat \<Rightarrow> nat \<Rightarrow> rat" where
  "rat_unit_coordinate k =
     (\<lambda>j. if j = k then 1 else 0)"

text \<open>
The following terminal elimination theorems depend only on the rational
forms introduced above. They make no use of a block design and therefore
belong outside the design locale.
\<close>

lemma rat_weighted_elimination_terminal_general:
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d W :: "nat \<Rightarrow> rat"
  fixes alpha beta delta :: rat
  assumes n_pos:
    "0 < n"
  assumes elimination_weights:
    "\<And>q. q < n - 1 \<Longrightarrow> W q = 1"
  assumes first_terminal_weight:
    "W (n - 1) = alpha"
  assumes second_terminal_weight:
    "W n = beta"
  assumes unit_diagonal:
    "\<And>q. q < n - 1 \<Longrightarrow> d q = 1"
  assumes last_diagonal:
    "d (n - 1) = delta"
  assumes initial:
    "\<And>x.
       rat_weighted_linear_squares_from
         n 0 (n + 1) W C x
       =
       rat_diagonal_form n d x"
  shows
    "\<And>y.
       alpha *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C (n - 1))
          y)^2
       +
       beta *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C n)
          y)^2
       =
       delta * (y (n - 1))^2"
proof -
  fix y

  have iterated:
    "rat_weighted_linear_squares_from
       n (n - 1) (n + 1) W
       (rat_elimination_coeffs n (n - 1) C) y
     =
     rat_diagonal_form n d
       (rat_zero_prefix (n - 1) y)"
    using rat_weighted_elimination_iterate[
      where n = n
        and Q = "n - 1"
        and m = "n + 1"
        and W = W
        and C = C
        and d = d,
      OF _ _ elimination_weights
         unit_diagonal initial]
    by simp

  have left:
    "rat_weighted_linear_squares_from
       n (n - 1) (n + 1) W
       (rat_elimination_coeffs n (n - 1) C) y
     =
     alpha *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C (n - 1))
          y)^2
     +
     beta *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C n)
          y)^2"
    using rat_weighted_terminal_two[
      where n = n
        and W = W
        and C = "rat_elimination_coeffs n (n - 1) C"
        and y = y,
      OF n_pos]
      first_terminal_weight second_terminal_weight
    by simp

  have right:
    "rat_diagonal_form n d
       (rat_zero_prefix (n - 1) y)
     =
     delta * (y (n - 1))^2"
    using rat_diagonal_form_zero_prefix_last[
      where n = n and d = d and y = y,
      OF n_pos]
      last_diagonal
    by simp

  show
    "alpha *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C (n - 1))
          y)^2
     +
     beta *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C n)
          y)^2
     =
     delta * (y (n - 1))^2"
    using iterated left right
    by simp
qed

text \<open>
The elimination leaves one diagonal coordinate free. We set this
coordinate to one and evaluate the two surviving linear forms.
The terminal identity then supplies a rational solution of the
required quadratic equation. This solution is nontrivial because
one of its coordinates is one. Multiplication by a common nonzero
denominator gives a nontrivial integer solution.
\<close>

lemma rat_weighted_elimination_terminal_solution_general:
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d W :: "nat \<Rightarrow> rat"
  fixes alpha beta :: rat
  assumes n_pos:
    "0 < n"
  assumes elimination_weights:
    "\<And>q. q < n - 1 \<Longrightarrow> W q = 1"
  assumes first_terminal_weight:
    "W (n - 1) = alpha"
  assumes second_terminal_weight:
    "W n = beta"
  assumes unit_diagonal:
    "\<And>q. q < n - 1 \<Longrightarrow> d q = 1"
  assumes last_diagonal:
    "d (n - 1) = 1"
  assumes initial:
    "\<And>x.
       rat_weighted_linear_squares_from
         n 0 (n + 1) W C x
       =
       rat_diagonal_form n d x"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 = alpha * y^2 + beta * z^2"
proof -
  let ?u = "rat_unit_coordinate (n - 1)"
  let ?y = "rat_linear_form n (rat_elimination_coeffs n (n - 1) C (n - 1)) ?u"
  let ?z = "rat_linear_form n (rat_elimination_coeffs n (n - 1) C n) ?u"
  have equation: "(1::rat)^2 = alpha * ?y^2 + beta * ?z^2"
    using rat_weighted_elimination_terminal_general[
      where n = n and C = C and d = d and W = W
        and alpha = alpha and beta = beta and delta = 1,
      OF n_pos elimination_weights first_terminal_weight second_terminal_weight
         unit_diagonal last_diagonal initial, of ?u]
    by (simp add: rat_unit_coordinate_def)
  show ?thesis
    apply (rule exI[of _ 1])
    apply (rule exI[of _ ?y])
    apply (rule exI[of _ ?z])
    using equation by simp
qed

lemma rat_weighted_elimination_terminal:
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d W :: "nat \<Rightarrow> rat"
  fixes lam delta :: rat
  assumes n_pos:
    "0 < n"
  assumes form_weights:
    "\<And>q. q < n \<Longrightarrow> W q = 1"
  assumes carried_weight:
    "W n = -lam"
  assumes unit_diagonal:
    "\<And>q. q < n - 1 \<Longrightarrow> d q = 1"
  assumes last_diagonal:
    "d (n - 1) = delta"
  assumes initial:
    "\<And>x.
       rat_weighted_linear_squares_from
         n 0 (n + 1) W C x
       =
       rat_diagonal_form n d x"
  shows
    "\<And>y.
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C (n - 1))
          y)^2
       -
       lam *
       (rat_linear_form n
          (rat_elimination_coeffs
            n (n - 1) C n)
          y)^2
       =
       delta * (y (n - 1))^2"
proof -
  have weights: "\<And>q. q < n - 1 \<Longrightarrow> W q = 1"
    using form_weights by simp
  have last_weight: "W (n - 1) = 1"
    using form_weights n_pos by simp
  show "\<And>y.
    (rat_linear_form n (rat_elimination_coeffs n (n - 1) C (n - 1)) y)^2
      - lam * (rat_linear_form n (rat_elimination_coeffs n (n - 1) C n) y)^2
      = delta * (y (n - 1))^2"
    using rat_weighted_elimination_terminal_general[
      where n = n and C = C and d = d and W = W
        and alpha = 1 and beta = "-lam" and delta = delta,
      OF n_pos weights last_weight carried_weight
         unit_diagonal last_diagonal initial]
    by simp
qed

text \<open>
After all nonterminal coordinates have been eliminated, the surviving
weighted identity involves only the final two linear forms and one
diagonal coordinate.  Choosing that coordinate to be one guarantees
that the resulting rational solution is nontrivial.
\<close>

lemma rat_weighted_elimination_nontrivial_solution:
  fixes C :: "nat \<Rightarrow> nat \<Rightarrow> rat"
  fixes d W :: "nat \<Rightarrow> rat"
  fixes lam delta :: rat
  assumes n_pos:
    "0 < n"
  assumes form_weights:
    "\<And>q. q < n \<Longrightarrow> W q = 1"
  assumes carried_weight:
    "W n = -lam"
  assumes unit_diagonal:
    "\<And>q. q < n - 1 \<Longrightarrow> d q = 1"
  assumes last_diagonal:
    "d (n - 1) = delta"
  assumes initial:
    "\<And>x.
       rat_weighted_linear_squares_from
         n 0 (n + 1) W C x
       =
       rat_diagonal_form n d x"
  shows
    "\<exists>x y z :: rat.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 = delta * y^2 + lam * z^2"
proof -
  let ?u = "rat_unit_coordinate (n - 1)"
  let ?x = "rat_linear_form n (rat_elimination_coeffs n (n - 1) C (n - 1)) ?u"
  let ?z = "rat_linear_form n (rat_elimination_coeffs n (n - 1) C n) ?u"
  have terminal: "?x^2 - lam * ?z^2 = delta"
    using rat_weighted_elimination_terminal[
      where n = n and C = C and d = d and W = W
        and lam = lam and delta = delta,
      OF n_pos form_weights carried_weight unit_diagonal last_diagonal initial,
      of ?u]
    by (simp add: rat_unit_coordinate_def)
  have equation: "?x^2 = delta * (1::rat)^2 + lam * ?z^2"
    using terminal by (simp add: diff_eq_eq)

  show ?thesis
    apply (rule exI[of _ ?x])
    apply (rule exI[of _ "1::rat"])
    apply (rule exI[of _ ?z])
    using equation by simp
qed

end
