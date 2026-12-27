(* Title: BRC_Quadratic_Forms
   Author: Craig Alan Feinstein
*)

theory BRC_Quadratic_Forms
  imports BRC_Even
begin

no_notation fps_nth (infixl "$" 75)

section \<open>The fundamental quadratic identity\<close>

text \<open>
The odd-order argument follows the classical ``rational equivalence'' proof.
We first turn the incidence-matrix identity into an equality of
quadratic forms.  A four-square identity then groups coordinates into
blocks of four.  Finally, rational elimination removes the remaining
linear forms one coordinate at a time.  The two possible residues of
the order modulo four require slightly different terminal forms.
\<close>

sublocale ordered_bibd \<subseteq> ordered_regular_pairwise_balance \<V>s \<B>s \<Lambda> \<r>
  by unfold_locales

text \<open>
We first derive the quadratic identity on which the odd-order argument
is based.  The all-ones part of the incidence-matrix equation contributes
the square of the sum of the coordinates, while the identity-matrix part
contributes the sum of their squares.  Combining these evaluations with
the incidence-matrix identity expresses a sum of squares of incidence
linear forms as a diagonal quadratic form.
\<close>

lemma all_ones_quadratic_form:
  fixes x :: "rat vec" and n m :: nat
  shows
    "(\<Sum>j\<in>{0..<n}. \<Sum>h\<in>{0..<n}.
       (of_nat m \<cdot>\<^sub>m J\<^sub>m n) $$ (j,h) *
       x $ (j) * x $ (h))
     =
     of_nat m * (\<Sum>j\<in>{0..<n}. x $ (j))^2"
proof -
  have J:
    "(of_nat m \<cdot>\<^sub>m J\<^sub>m n) $$ (j,h) = of_nat m"
    if "j < n" and "h < n"
    for j h
    using that
    by simp

  have
    "(\<Sum>j\<in>{0..<n}. \<Sum>h\<in>{0..<n}.
       (of_nat m \<cdot>\<^sub>m J\<^sub>m n) $$ (j,h) *
       x $ (j) * x $ (h))
     =
     (\<Sum>j=0..<n. \<Sum>h=0..<n.
       of_nat m * x $ (j) * x $ (h))"
    using J
    by simp
  also have
    "... =
     (\<Sum>j=0..<n. \<Sum>h=0..<n.
       of_nat m * (x $ (j) * x $ (h)))"
    by (simp add: algebra_simps)
  also have
    "... =
     (\<Sum>j\<in>{0..<n}.
       of_nat m *
       (\<Sum>h\<in>{0..<n}. x $ (j) * x $ (h)))"
    by (simp add: sum_distrib_left)
  also have
    "... =
     of_nat m *
     (\<Sum>j\<in>{0..<n}.
       \<Sum>h\<in>{0..<n}. x $ (j) * x $ (h))"
    by (simp add: sum_distrib_left)
  also have
    "... =
     of_nat m *
     ((\<Sum>j\<in>{0..<n}. x $ (j)) *
      (\<Sum>h\<in>{0..<n}. x $ (h)))"
    by (metis sum_product)
  also have
    "... =
     of_nat m * (\<Sum>j\<in>{0..<n}. x $ (j))^2"
    by (metis power2_eq_square)
  finally show ?thesis .
qed

lemma identity_matrix_quadratic_form:
  fixes x :: "rat vec" and n m :: nat
  shows
    "(\<Sum>j<n. \<Sum>h<n.
       (rat_of_nat m \<cdot>\<^sub>m 1\<^sub>m n) $$ (j,h) *
       x $ (j) * x $ (h))
     =
     rat_of_nat m *
     (\<Sum>j<n. (x $ (j))^2)"
proof -
  have diagonal_entry:
    "rat_of_nat m *
       (if j = h then 1 else 0) *
       x $ (j) * x $ (h)
     =
     (if j = h
      then rat_of_nat m *
           x $ (j) * x $ (h)
      else 0)"
    for j h
    by auto

  have
    "(\<Sum>j<n. \<Sum>h<n.
       (rat_of_nat m \<cdot>\<^sub>m 1\<^sub>m n) $$ (j,h) *
       x $ (j) * x $ (h))
     =
     (\<Sum>j<n. \<Sum>h<n.
       rat_of_nat m *
       (if j = h then 1 else 0) *
       x $ (j) * x $ (h))"
    unfolding one_mat_def
    by simp
  also have
    "... =
     (\<Sum>j<n. \<Sum>h<n.
       if j = h
       then rat_of_nat m *
            x $ (j) * x $ (h)
       else 0)"
    by (subst diagonal_entry, simp)
  also have
    "... =
     (\<Sum>j<n.
       rat_of_nat m *
       x $ (j) * x $ (j))"
    by simp
  also have
    "... =
     rat_of_nat m *
     (\<Sum>j<n. x $ (j) * x $ (j))"
    by (simp add: sum_distrib_left mult.assoc)
  also have
    "... =
     rat_of_nat m *
     (\<Sum>j<n. (x $ (j))^2)"
    unfolding power2_eq_square
    by simp
  finally show ?thesis .
qed

context ordered_sym_bibd
begin

text \<open>
Adding the preceding two evaluations gives the quadratic form associated
with the decomposition of the incidence Gram matrix into its all-ones
and identity-matrix components.
\<close>

lemma incidence_diagonal_quadratic_form:
  fixes x :: "rat vec"
  shows "(\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h)))) +
    (\<Sum>j \<in> {0..<\<v>}.(\<Sum>h \<in> {0..<\<v>}.(of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) *
    x $ (j) * x $ (h))) = of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2 +
    of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
proof -
  have lam: "(\<Sum>j \<in>{0..<\<v>} .(\<Sum>h \<in>{0..<\<v>} .(of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h))) =
    of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2"
  proof -
    have "(of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v> :: rat mat)) = (of_nat \<Lambda> \<cdot>\<^sub>m (J\<^sub>m \<v> :: rat mat))"
      by simp
    then show ?thesis using all_ones_quadratic_form[where x=x and n="\<v>" and m="\<Lambda>"] by fastforce
  qed
  have ord: "(\<Sum>j \<in>{0..<\<v>} .(\<Sum>h \<in>{0..<\<v>}.(of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h))) =
        of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
  proof -
    have eq: "(of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v> :: rat mat)) = (rat_of_nat (\<r> - \<Lambda>) \<cdot>\<^sub>m (1\<^sub>m \<v> :: rat mat))"
      by simp
    have "(\<Sum>j \<in>{0..<\<v>} .(\<Sum>h \<in>{0..<\<v>}.(of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h))) =
          (\<Sum>j \<in>{0..<\<v>} .(\<Sum>h \<in>{0..<\<v>}.(rat_of_nat (\<r> - \<Lambda>) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h)))"
      using eq by metis
    also have "... = rat_of_nat (\<r> - \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
      using identity_matrix_quadratic_form[where x=x and n="\<v>" and m="\<r> - \<Lambda>"] by (simp add: atLeast0LessThan)
    also have "... = of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
      by simp
    finally show ?thesis .
  qed
  show ?thesis using lam ord by simp
qed

text \<open>
The entries of @{term "N * N\<^sup>T"} are inner products of rows of the
incidence matrix.  Expanding those entries converts the matrix quadratic
form into a triple sum over rows and columns.  The incidence-matrix
identity then evaluates that triple sum as the diagonal quadratic form
derived above.
\<close>

lemma incidence_gram_quadratic_identity:
  fixes x :: "rat vec"
  shows "(\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}. (\<Sum>i \<in> {0..<\<v>}.
    of_int (N $$ (j,i)) * of_int (N $$ (h,i))) * x $ (j) * x $ (h))) =
     of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2 +
     of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
proof -
  have matdef: "(\<Sum>i \<in>{0..<\<v>} .
    of_int (N $$ (j,i)) * of_int (N $$ (h,i))) = of_int ((N * N\<^sup>T) $$ (j, h))"
    if "h < \<v>" "j < \<v>" for h j
    using transpose_mat_mult_entries[of "j" "N" "h"]
    local.symmetric that by simp
  have matcond: "of_int ((N * N\<^sup>T) $$ (j, h)) =
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>) + of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) :: rat)"
    if "h < \<v>" "j < \<v>" for h j
    using rpbd_incidence_matrix_cond that(1) that(2) by simp
  have sum_eq_rLambda: "(\<Sum>i \<in> {0..<\<v>}. of_int (N $$ (j,i)) * of_int (N $$ (h,i))) =
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>) + of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) :: rat)"
    if "h < \<v>" "j < \<v>" for h j
  proof -
    have "(\<Sum>i \<in>{0..<\<v>} . of_int (N $$ (j,i)) * of_int (N $$ (h,i))) = of_int ((N * N\<^sup>T) $$ (j, h))"
      using matdef[OF that] .
    also have "... = ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>) + of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) :: rat)"
      using matcond[OF that] .
    finally show ?thesis .
  qed
  have "(\<Sum>i \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * of_int (N $$ (h, i))) * x $ (j) * x $ (h) =
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>) + of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h)) *
    x $ (j) * x $ (h)" if "h < \<v>" "j < \<v>" for h j
    using sum_eq_rLambda[OF that] by simp
  then have "(\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}. (\<Sum>i \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * of_int (N $$ (h, i))) * x $ (j) * x $ (h))) =
    (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>) + of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h)) *
     x $ (j) * x $ (h)))" by (intro sum.mono_neutral_cong_right) auto
  also have "... = (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h)) +
    (of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h)))"
    by (simp add: algebra_simps sum_distrib_left sum_distrib_right)
  also have "... = (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h))) +
    (\<Sum>h \<in> {0..<\<v>}.(of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) *
    x $ (j) * x $ (h)))" by (simp add: sum.distrib)
  also have "... = (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    ((of_int (int \<Lambda>) \<cdot>\<^sub>m (J\<^sub>m \<v>)) $$ (j, h) * x $ (j) * x $ (h)))) +
    (\<Sum>j \<in> {0..<\<v>}.(\<Sum>h \<in> {0..<\<v>}. (of_int (int (\<r> - \<Lambda>)) \<cdot>\<^sub>m (1\<^sub>m \<v>)) $$ (j, h) *
    x $ (j) * x $ (h)))"
    by (simp add: sum.distrib)
  also have final_equ:  "... = of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2 +
     of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
    using incidence_diagonal_quadratic_form by simp
  finally show ?thesis .
qed

text \<open>
Expanding each squared incidence linear form and reordering the three
finite sums gives the quadratic form evaluated in
@{thm incidence_gram_quadratic_identity}.  Symmetry supplies
@{term "\<r> = \<k>"}.  The resulting identity says that the sum of the
squares of the incidence linear forms equals the index times the square of
the coordinate sum, plus the block-size difference times the sum of the
coordinate squares. This is the starting point for the four-square
transformations used in both odd congruence cases.
\<close>

lemma brc_x_equation:
  fixes x :: "rat vec"
  shows "(\<Sum>i \<in> {0..<\<v>}.(\<Sum>h \<in> {0..<\<v>}. of_int (N $$ (h,i)) * x $ (h))^2) =
     of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2 +
     of_int (int (\<k> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
proof -
  have r_eq_k: "\<r> = \<k>" using rep_value_sym by simp
  have "(\<Sum>i \<in> {0..<\<v>}.(\<Sum>h \<in> {0..<\<v>}. of_int (N $$ (h,i)) * x $ (h))^2) =
    (\<Sum>i \<in> {0..<\<v>}. (\<Sum>j \<in> {0..<\<v>}. of_int (N $$ (j, i)) *
    x $ (j)) * (\<Sum>h \<in> {0..<\<v>}. of_int (N $$ (h,i)) * x $ (h)))"
    by (simp add: power2_eq_square)
  also have "... = (\<Sum>i \<in> {0..<\<v>}. (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    (of_int (N $$ (j, i)) * x $ (j)) * (of_int (N $$ (h,i)) * x $ (h)))))"
    by (metis (no_types) sum_product)
  also have "... = (\<Sum>i \<in> {0..<\<v>}. (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * (x $ (j) * of_int (N $$ (h,i))) * x $ (h))))"
    by (simp add: algebra_simps)
  also have "... = (\<Sum>i \<in> {0..<\<v>}. (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * (of_int (N $$ (h,i)) * x $ (j)) * x $ (h))))"
    by (metis (no_types, lifting) mult_of_int_commute sum.cong)
  also have "... = (\<Sum>i \<in> {0..<\<v>}. (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * of_int (N $$ (h,i)) * x $ (j) * x $ (h))))"
    by (simp add: algebra_simps)
  also have "... = (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}. (\<Sum>i \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * of_int (N $$ (h,i)) * x $ (j) * x $ (h))))"
    using sum_reorder_triple[of "\<lambda> i j h . of_int (N $$ (j, i)) * of_int (N $$ (h,i)) *
        x $ (j) * x $ (h)" "{0..<\<v>}" "{0..<\<v>}" "{0..<\<v>}"]
    by blast
  also have "... = (\<Sum>j \<in> {0..<\<v>}. (\<Sum>h \<in> {0..<\<v>}. (\<Sum>i \<in> {0..<\<v>}.
    of_int (N $$ (j, i)) * of_int (N $$ (h,i))) * x $ (j) * x $ (h)))"
    by (simp add: algebra_simps sum_distrib_left sum_distrib_right)
  also have "... = of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}.(x $ (j)))^2 +
     of_int (int (\<r> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
    using incidence_gram_quadratic_identity by simp
  also have "... = of_int (int \<Lambda>) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j)))^2 +
     of_int (int (\<k> - \<Lambda>)) * (\<Sum>j \<in> {0..<\<v>}. (x $ (j))^2)"
    using r_eq_k by simp
  finally show ?thesis .
qed

end

end
