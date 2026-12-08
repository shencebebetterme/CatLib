module

public import CatLib.Classification.RankFour.QuarticOrbitPolynomial

/-! # The two weighted moments of the quartic ratio in §3.5

In the notation of Dong–Palcoux–Plessis, `x` consists of the four
conjugates of α and `q` of the reciprocal signed codegree. The equations
Tr(q) = Tr(qα) = 1 determine the first two weighted moments. -/

@[expose] public section
namespace CatLib.RankFour.QuarticDescent
open QuarticBounds.Outside

/-- Tr(α) < 14 follows from the signed Fourier bound for the pair formed
by the two smallest weights. -/
theorem trace_lt_fourteen (x q : Fin 4 → ℝ) (positive : ∀ i, 0 < x i)
    (weights : ∀ i, 0 < q i) (small : x 0 ≤ 1) (least : q 0 ≤ q 1)
    (second : ∀ i : Fin 3, q 1 ≤ q i.succ) (mass : ∑ i, q i = 1)
    (moment : ∑ i, q i * x i = 1)
    (fourier : (2 * (q 0 + q 1) - 1)^2 ≤ 1/2) : ∑ i, x i < 14 := by
  simp only [Fin.sum_univ_four] at mass moment ⊢
  let u := q 0 + q 1
  have ulo : 1 < 7*u := by
    change 1 < 7 * (q 0 + q 1)
    by_contra! h
    nlinarith only [fourier, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/7)
      (show (5:ℝ)/7 ≤ 1-2*(q 0+q 1) by linarith)]
  have uhi : u ≤ 1 := by dsimp [u]; linarith [weights 2, weights 3]
  have upper : q 1 * (x 0 + x 1 + x 2 + x 3) ≤ 1 + q 1 - q 0 := by
    have two : q 1 ≤ q 2 := second 1
    have three : q 1 ≤ q 3 := second 2
    nlinarith only [moment,mul_nonneg (sub_nonneg.mpr two) (positive 2).le,
      mul_nonneg (sub_nonneg.mpr three) (positive 3).le,
      mul_nonneg (sub_nonneg.mpr least) (sub_nonneg.mpr small)]
  have h : (x 0 + x 1 + x 2 + x 3) * u ≤ 2 := by
    apply le_of_mul_le_mul_left (a := q 1) _ (weights 1)
    calc q 1 * ((x 0 + x 1 + x 2 + x 3) * u)
        = (q 1 * (x 0 + x 1 + x 2 + x 3)) * u := by ring
      _ ≤ (1 + q 1 - q 0) * u := mul_le_mul_of_nonneg_right upper (by linarith)
      _ ≤ q 1 * 2 := by
        have h := mul_nonneg (sub_nonneg.mpr least) (sub_nonneg.mpr uhi)
        dsimp only [u] at h ⊢
        nlinarith only [h]
  by_contra! big
  nlinarith only [h,ulo,mul_le_mul_of_nonneg_right big (show 0 ≤ u by linarith)]

/-- The value of the monic quartic P, its derivative, and the numerator
in formula (3.10), in Horner form for exact rational evaluation. -/
def poly {R : Type*} [Ring R] (P : Coefficients) (y : R) : R :=
  (((y-P.t)*y+P.s)*y-P.k)*y+P.h

def deriv {R : Type*} [Ring R] (P : Coefficients) (y : R) : R :=
  ((4*y-3*P.t)*y+2*P.s)*y-P.k

def numerator {R : Type*} [Ring R] (P : Coefficients) (m₂ m₃ y : R) : R :=
  ((y+(1-P.t))*y+(P.s-P.t+m₂))*y+(m₃-P.t*m₂+P.s-P.k)

/-- Partial fractions: the two moments m₂,m₃ determine each individual
weight. The cross-multiplied identity also holds for coincident roots. -/
theorem recover_weight (P : Coefficients) (x q : Fin 4 → ℝ)
    (roots : P.roots (x 0) (x 1) (x 2) (x 3))
    (mass : ∑ i, q i = 1) (first : ∑ i, q i * x i = 1)
    (m₂ m₃ : ℝ) (second : ∑ i, q i * x i^2 = m₂) (third : ∑ i, q i * x i^3 = m₃)
    (i : Fin 4) : q i * deriv P (x i) = numerator P m₂ m₃ (x i) := by
  obtain ⟨t,s,k,_⟩ := roots
  simp only [Fin.sum_univ_four] at mass first second third
  simp only [deriv,numerator,t,s,k,←second,←third]
  linear_combination (norm := skip)
    ((x i)^3-(x 0+x 1+x 2+x 3)*(x i)^2+
      (x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3)*(x i)-
      (x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3))*mass +
    ((x i)^2-(x 0+x 1+x 2+x 3)*(x i)+
      (x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3))*first
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl | rfl <;> ring

/-- Strict arithmetic–geometric mean for the square norm. Distinctness in
one pair suffices for the strict lower trace bound. -/
theorem trace_sq_gt_sixteen (a b c d u : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (pd : 0<d) (pu : 0≤u) (ab : a≠b) (h : a*b*c*d=u^2) :
    16*u < (a+b+c+d)^2 := by
  have first : 4*a*b<(a+b)^2 := by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ab)]
  have last : 4*c*d≤(c+d)^2 := by nlinarith only [sq_nonneg (c-d)]
  have product := (mul_lt_mul_of_pos_right first (sq_pos_of_pos (add_pos pc pd)))
  have product' := mul_le_mul_of_nonneg_left last (show 0≤4*a*b by positivity)
  have pair : 4*u<(a+b)*(c+d) := (sq_lt_sq₀ (by positivity) (by positivity)).mp
    (by nlinarith only [product,product',h])
  nlinarith only [pair,sq_nonneg (a+b-(c+d))]

set_option maxHeartbeats 600000 in
/-- A transitive orbit of four distinct roots makes the integral orbit
polynomial the minimal polynomial. -/
theorem irreducible_of_transitive_roots (P : Coefficients) (x : Fin 4 → ℂ)
    (r : P.complexRoots (x 0) (x 1) (x 2) (x 3)) (inj : Function.Injective x)
    (integral : IsIntegral ℤ (x 0)) (orbit : ∀ i,∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (x 0)=x i) :
    Irreducible P.polynomial := by
  classical
  let M := minpoly ℤ (x 0)
  let G := M.map (algebraMap ℤ ℂ)
  have root (i) : Polynomial.aeval (x i) M=0 := by
    obtain ⟨σ,h⟩ := orbit i
    rw [←h,←show (σ.toAlgHom.restrictScalars ℤ) (x 0)=σ (x 0) from rfl,
      Polynomial.aeval_algHom_apply]
    simp [M,minpoly.aeval]
  have mon : M.Monic := minpoly.monic integral
  have sub : Finset.univ.image x ⊆ G.roots.toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (mon.map _).ne_zero]
    simpa only [Polynomial.IsRoot,G,Polynomial.eval_map,Polynomial.aeval_def] using root i
  have card := (Finset.card_le_card sub).trans (G.roots.toFinset_card_le.trans G.card_roots')
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
  have lower : 4≤M.natDegree := card.trans (Polynomial.natDegree_map_le ..)
  have pRoot : Polynomial.aeval (x 0) P.polynomial=0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,P.map_polynomial r,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  have pMon : P.polynomial.Monic := by
    let Q := -(Polynomial.C P.t)*Polynomial.X^3+Polynomial.C P.s*Polynomial.X^2-Polynomial.C P.k*Polynomial.X+Polynomial.C P.h
    rw [show P.polynomial=Polynomial.X^4+Q by unfold Coefficients.polynomial Q;ring]
    apply Polynomial.monic_X_pow_add
    unfold Q
    compute_degree; norm_num
  have eq : M=P.polynomial := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (minpoly.isIntegrallyClosed_dvd integral pRoot)
    ((show P.polynomial.natDegree≤4 by unfold Coefficients.polynomial; compute_degree).trans lower)
    (mon.trans pMon.symm)
  rw [←eq]
  exact minpoly.irreducible integral

/-- The squared absolute values of the three nontrivial Fourier
coefficients of a real function on the Klein group or on the cyclic group
of order four. In the cyclic case the two faithful characters are conjugate. -/
def fourierSquares (cyclic : Bool) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  let a := q 0; let b := q 1; let c := q 2; let d := q 3
  if cyclic then ![(a-b+c-d)^2,(a-c)^2+(b-d)^2,(a-c)^2+(b-d)^2]
  else ![(a-b+c-d)^2,(a+b-c-d)^2,(a-b-c+d)^2]

/-- Unnormalized Parseval in either quartic abelian Galois group. -/
theorem quartic_parseval (cyclic : Bool) (q : Fin 4 → ℝ) :
    4*∑ i,(q i)^2=(∑ i,q i)^2+∑ j,fourierSquares cyclic q j := by
  cases cyclic <;> simp [fourierSquares,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

/-- The uniform conductor estimate on the three nontrivial Fourier
coefficients bounds the sum of the squared weights by 5/8. -/
theorem trace_sq_le_five_eighths (cyclic : Bool) (q : Fin 4 → ℝ)
    (mass : ∑ i,q i=1) (bound : ∀ j,fourierSquares cyclic q j≤1/2) :
    ∑ i,(q i)^2 ≤ 5/8 := by
  have parseval := quartic_parseval cyclic q
  rw [mass,Fin.sum_univ_three] at parseval
  linarith [bound 0,bound 1,bound 2]

/-- The three pair bounds in §3.5 alone imply the same Parseval estimate.
This formulation does not require choosing a generator of the Galois group. -/
theorem trace_sq_le_of_pairs (q : Fin 4 → ℝ) (mass : ∑ i,q i=1)
    (pairs : ∀ j : Fin 3,(2*(q 0+q j.succ)-1)^2≤1/2) :
    ∑ i,(q i)^2≤5/8 := by
  apply trace_sq_le_five_eighths false q mass
  rw [Fin.sum_univ_four] at mass
  intro j
  fin_cases j <;> simp only [fourierSquares,Bool.false_eq_true,ite_false]
  · convert pairs 1 using 2; apply congrArg (fun t : ℝ => t^2); norm_num [Fin.succ]; linarith
  · convert pairs 0 using 2; apply congrArg (fun t : ℝ => t^2); norm_num [Fin.succ]; linarith
  · convert pairs 2 using 2; apply congrArg (fun t : ℝ => t^2); norm_num [Fin.succ]; linarith

/-- The conductor of a nontrivial real quadratic character is at least
five, and that of a faithful quartic character is at least fifteen.
These bounds give the pair estimates for either group of order four. -/
theorem pairs_of_conductor_estimates (cyclic : Bool) (q : Fin 4 → ℝ)
    (mass : ∑ i,q i=1) (c : Fin 3 → ℕ)
    (real_conductor : ∀ j,5≤c j)
    (faithful_conductor : cyclic=true → ∀ j : Fin 3,j≠0 → 15≤c j)
    (conductor : ∀ j, fourierSquares cyclic q j≤((c j).gcd 4:ℝ)/(c j)) :
    ∀ j : Fin 3,(2*(q 0+q j.succ)-1)^2≤1/2 := by
  have bound (n : ℕ) (lo : 5≤n) : 2*n.gcd 4≤n := by
    by_cases h : 8≤n
    · have := Nat.gcd_le_right n (by decide : 0<4); omega
    · interval_cases n <;> decide
  have faithful (n : ℕ) (lo : 15≤n) : 4*n.gcd 4≤n := by
    by_cases h : 16≤n
    · have := Nat.gcd_le_right n (by decide : 0<4); omega
    · obtain rfl : n=15 := by omega
      decide
  have ratio (n k : ℕ) (np : 0<n) (kp : 0<k) (lim : k*n.gcd 4≤n) :
      (n.gcd 4:ℝ)/n≤1/k := by
    apply (div_le_div_iff₀ (by exact_mod_cast np) (by exact_mod_cast kp)).mpr
    simpa only [one_mul,mul_one,mul_comm] using (show (k:ℝ)*n.gcd 4≤n by exact_mod_cast lim)
  have all (j) : fourierSquares cyclic q j≤1/2 :=
    (conductor j).trans (ratio _ 2 (by have := real_conductor j;omega) (by decide) (bound _ (real_conductor j)))
  have two (h : cyclic=true) (j) (ne : j≠0) : fourierSquares cyclic q j≤1/4 :=
    (conductor j).trans (ratio _ 4 (by have := real_conductor j;omega) (by decide) (faithful _ (faithful_conductor h j ne)))
  rw [Fin.sum_univ_four] at mass
  intro j
  have f0 := all 0
  cases cyclic
  · have f1 := all 1; have f2 := all 2
    simp [fourierSquares] at f0 f1 f2
    fin_cases j
    · change (2*(q 0+q 1)-1)^2≤1/2
      rw [show 2*(q 0+q 1)-1=q 0+q 1-q 2-q 3 by linarith]; simpa only [one_div] using f1
    · change (2*(q 0+q 2)-1)^2≤1/2
      rw [show 2*(q 0+q 2)-1=q 0-q 1+q 2-q 3 by linarith]; simpa only [one_div] using f0
    · change (2*(q 0+q 3)-1)^2≤1/2
      rw [show 2*(q 0+q 3)-1=q 0-q 1-q 2+q 3 by linarith]; simpa only [one_div] using f2
  · have f1 := two rfl 1 (by decide)
    simp [fourierSquares] at f0 f1
    fin_cases j
    · change (2*(q 0+q 1)-1)^2≤1/2
      rw [show 2*(q 0+q 1)-1=(q 0-q 2)+(q 1-q 3) by linarith]
      nlinarith only [f1,sq_nonneg ((q 0-q 2)-(q 1-q 3))]
    · change (2*(q 0+q 2)-1)^2≤1/2
      rw [show 2*(q 0+q 2)-1=q 0-q 1+q 2-q 3 by linarith]; simpa only [one_div] using f0
    · change (2*(q 0+q 3)-1)^2≤1/2
      rw [show 2*(q 0+q 3)-1=(q 0-q 2)-(q 1-q 3) by linarith]
      nlinarith only [f1,sq_nonneg ((q 0-q 2)+(q 1-q 3))]

end CatLib.RankFour.QuarticDescent
