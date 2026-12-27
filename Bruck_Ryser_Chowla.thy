(* Title: Bruck_Ryser_Chowla
   Author: Craig Alan Feinstein
*)

theory Bruck_Ryser_Chowla
  imports BRC_Plus BRC_Minus
begin

section \<open>Clearing denominators and assembling the theorem\<close>

text \<open>
The elimination argument naturally yields rational witnesses. A common
denominator converts them to integer witnesses; homogeneity of the
quadratic equation preserves both the equality and nontriviality. The
final theorem then combines the two odd residue classes modulo four.

The next two lemmas are generic facts about rational quadratic equations.
They clear denominators without using any incidence-matrix or design
assumption, so they are kept outside the design locale.
\<close>

lemma rat_as_int_quotient:
  fixes r :: rat
  obtains n d :: int where
    "d \<noteq> 0"
    "r = of_int n / of_int d"
proof -
  obtain n d :: int where q: "quotient_of r = (n,d)"
    by (cases "quotient_of r") auto
  have "d \<noteq> 0"
    using Rat.quotient_of_denom_pos[OF q] by simp
  then show thesis
    using that Rat.quotient_of_div[OF q] by blast
qed

lemma rat_quadratic_solution_to_int:
  fixes A B :: int
  fixes x y z :: rat
  assumes nonzero:
    "x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0"
  assumes equation:
    "x^2 =
       of_int A * y^2 +
       of_int B * z^2"
  shows
    "\<exists>X Y Z :: int.
       (X \<noteq> 0 \<or> Y \<noteq> 0 \<or> Z \<noteq> 0) \<and>
       X^2 = A * Y^2 + B * Z^2"
proof -
  obtain nx dx :: int where dx: "dx \<noteq> 0"
    and x_rep: "x = of_int nx / of_int dx"
    using rat_as_int_quotient[of x] by blast
  obtain ny dy :: int where dy: "dy \<noteq> 0"
    and y_rep: "y = of_int ny / of_int dy"
    using rat_as_int_quotient[of y] by blast
  obtain nz dz :: int where dz: "dz \<noteq> 0"
    and z_rep: "z = of_int nz / of_int dz"
    using rat_as_int_quotient[of z] by blast

  let ?D = "dx * dy * dz"
  let ?X = "nx * dy * dz"
  let ?Y = "ny * dx * dz"
  let ?Z = "nz * dx * dy"
  have scale_x: "(of_int ?D :: rat) * x = of_int ?X"
    unfolding x_rep using dx by simp
  have scale_y: "(of_int ?D :: rat) * y = of_int ?Y"
    unfolding y_rep using dy by simp
  have scale_z: "(of_int ?D :: rat) * z = of_int ?Z"
    unfolding z_rep using dz by simp

  have scaled_equation:
    "((of_int ?D :: rat) * x)^2 =
      of_int A * ((of_int ?D :: rat) * y)^2 +
      of_int B * ((of_int ?D :: rat) * z)^2"
  proof -
    have "((of_int ?D :: rat) * x)^2 = (of_int ?D :: rat)^2 * x^2"
      by (simp add: power2_eq_square)
    also have "... = (of_int ?D :: rat)^2 * (of_int A * y^2 + of_int B * z^2)"
      using equation by simp
    also have "... = of_int A * ((of_int ?D :: rat) * y)^2 +
        of_int B * ((of_int ?D :: rat) * z)^2"
      by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis .
  qed
  have rat_equation:
    "(of_int ?X :: rat)^2 = of_int A * (of_int ?Y :: rat)^2 +
      of_int B * (of_int ?Z :: rat)^2"
    using scaled_equation by (simp only: scale_x scale_y scale_z)
  have cast_equation:
    "(of_int (?X^2) :: rat) = of_int (A * ?Y^2 + B * ?Z^2)"
    using rat_equation by simp
  have int_equation: "?X^2 = A * ?Y^2 + B * ?Z^2"
    using cast_equation by (metis of_int_eq_iff)
  have int_nonzero: "?X \<noteq> 0 \<or> ?Y \<noteq> 0 \<or> ?Z \<noteq> 0"
    using nonzero dx dy dz unfolding x_rep y_rep z_rep by auto
  show ?thesis
    using int_nonzero int_equation by blast
qed

context ordered_sym_bibd
begin

lemma brc_sign_plus:
  assumes v_form:
    "\<v> = 4 * w + 1"
  shows
    "(-1::int)^((\<v> - 1) div 2) = 1"
proof -
  have exponent:
    "(\<v> - 1) div 2 = 2*w"
    using v_form
    by simp

  show ?thesis
    unfolding exponent
    by (simp add: power_mult)
qed

lemma brc_sign_minus:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  shows
    "(-1::int)^((\<v> - 1) div 2) = -1"
proof -
  obtain s where w_eq:
    "w = Suc s"
    using w_pos
    by (cases w) auto

  have v_eq:
    "\<v> = 4*s + 3"
    using v_form w_eq
    by simp

  have exponent:
    "(\<v> - 1) div 2 = 2*s + 1"
    using v_eq
    by simp

  show ?thesis
    unfolding exponent
    by (simp add: power_add power_mult)
qed

lemma brc_plus_integer_solution_exists:
  assumes v_form:
    "\<v> = 4 * w + 1"
  shows
    "\<exists>x y z :: int.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         int (\<k> - \<Lambda>) * y^2 +
         int \<Lambda> * z^2"
proof -
  obtain x y z :: rat where nz:
    "x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0"
    and eq:
    "x^2 =
       of_nat (\<k> - \<Lambda>) * y^2 +
       of_nat \<Lambda> * z^2"
    using brc_plus_rational_solution_exists[
      OF v_form]
    by blast

  have eq_cast:
    "x^2 =
       of_int (int (\<k> - \<Lambda>)) * y^2 +
       of_int (int \<Lambda>) * z^2"
    using eq
    by simp

  show ?thesis
    using rat_quadratic_solution_to_int[
      where A = "int (\<k> - \<Lambda>)"
        and B = "int \<Lambda>"
        and x = x and y = y and z = z,
      OF nz eq_cast]
    .
qed

lemma brc_minus_integer_solution_exists:
  assumes v_form:
    "\<v> = 4 * w - 1"
  assumes w_pos:
    "0 < w"
  shows
    "\<exists>x y z :: int.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         int (\<k> - \<Lambda>) * y^2 -
         int \<Lambda> * z^2"
proof -
  obtain x y z :: rat where nz:
    "x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0"
    and eq:
    "x^2 =
       of_nat (\<k> - \<Lambda>) * y^2 -
       of_nat \<Lambda> * z^2"
    using brc_minus_rational_solution_exists[
      OF v_form w_pos]
    by blast

  have eq_cast:
    "x^2 =
       of_int (int (\<k> - \<Lambda>)) * y^2 +
       of_int (- int \<Lambda>) * z^2"
    using eq
    by simp

  obtain X Y Z :: int where nz_int:
    "X \<noteq> 0 \<or> Y \<noteq> 0 \<or> Z \<noteq> 0"
    and eq_int:
    "X^2 =
       int (\<k> - \<Lambda>) * Y^2 +
       (- int \<Lambda>) * Z^2"
    using rat_quadratic_solution_to_int[
      where A = "int (\<k> - \<Lambda>)"
        and B = "- int \<Lambda>"
        and x = x and y = y and z = z,
      OF nz eq_cast]
    by blast

  have eq_minus:
    "X^2 =
       int (\<k> - \<Lambda>) * Y^2 -
       int \<Lambda> * Z^2"
    using eq_int
    by simp

  show ?thesis
    using nz_int eq_minus
    by blast
qed

text \<open>
Every odd natural number is congruent to either 1 or 3 modulo 4.
The preceding results supply an integer solution with a plus sign in the
first case and a minus sign in the second.  The corresponding power of
-1 rewrites these two equations as one uniform statement.
\<close>

theorem bruck_ryser_chowla_odd:
  assumes odd_v:
    "odd \<v>"
  shows
    "\<exists>x y z :: int.
       (x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0) \<and>
       x^2 =
         int (\<k> - \<Lambda>) * y^2 +
         (-1::int)^((\<v> - 1) div 2) *
         int \<Lambda> * z^2"
proof -
  have "\<v> mod 4 = 1 \<or> \<v> mod 4 = 3"
    using odd_v by presburger
  then show ?thesis
  proof
    assume "\<v> mod 4 = 1"
    then obtain w where v_form: "\<v> = 4 * w + 1"
      using brc_v_eq_4w_plus_1 by blast
    show ?thesis
      using brc_plus_integer_solution_exists[OF v_form]
      unfolding brc_sign_plus[OF v_form]
      by simp
  next
    assume "\<v> mod 4 = 3"
    then obtain w where w_pos: "0 < w" and v_form: "\<v> = 4 * w - 1"
      using brc_v_eq_4w_minus_1 by blast
    show ?thesis
      using brc_minus_integer_solution_exists[OF v_form w_pos]
      unfolding brc_sign_minus[OF v_form w_pos]
      by simp
  qed
qed

end

end
