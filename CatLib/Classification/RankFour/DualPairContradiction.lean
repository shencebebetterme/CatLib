/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:29:46 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairNormComparison

/-! # Exclusion of both possible signed quadratic forms -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.DualPairQuadraticWitness
open IntermediateField

private theorem fixed_root_one (σ : ℂ ≃+* ℂ) {x x' : ℝ} (val : σ (x:ℂ)=(x':ℂ))
    (h : x^2=1) : x=x' := by
  rcases (sq_eq_one_iff.mp h) with hx|hx <;> rw [hx] at val ⊢ <;> norm_num at val ⊢ <;> exact_mod_cast val

private theorem distinct_quadratic_roots {x y m n : ℝ} (ne : x ≠ y)
    (hx : x^2=n+m*x) (hy : y^2=n+m*y) : x+y=m ∧ x*y = -n := by
  have p : (x-y)*(x+y-m)=0 := by linear_combination hx-hy
  have eq := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr ne)
  exact ⟨by linarith only [eq],by nlinarith only [hx,congrArg (x*·) eq]⟩

private theorem upper_quadratic_root {x y m n : ℝ} (_hn : 0<n) (order : y^2 ≤ x^2)
    (xy : x*y = -n) (rel : x^2=n+m*x) :
    |x|^2=n+|m| * |x| := by
  have mag : n ≤ x^2 := by
    have p : n^2 ≤ (x^2)^2 := by
      have E := mul_le_mul_of_nonneg_left order (sq_nonneg x)
      nlinarith only [E,congrArg (·^2) xy]
    nlinarith only [p,_hn,sq_nonneg x]
  have pos : 0 ≤ m*x := by linarith only [mag,rel]
  rw [sq_abs,←abs_mul,abs_of_nonneg pos,rel]

private theorem odd_square_even_square {u v : ℤ} (hu : u%2=1) (hv : v%2=0) :
    (2+u^2+2*v^2)%8=3 := by
  have bu := Int.emod_lt_of_pos u (by decide : (0:ℤ)<8)
  have bv := Int.emod_lt_of_pos v (by decide : (0:ℤ)<8)
  have lu := Int.emod_nonneg u (by decide : (8:ℤ)≠0)
  have lv := Int.emod_nonneg v (by decide : (8:ℤ)≠0)
  have U : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
  have V : v%8=0 ∨ v%8=2 ∨ v%8=4 ∨ v%8=6 := by omega
  have us : u^2%8=1 := by rw [sq,Int.mul_emod];rcases U with h|h|h|h <;> simp [h]
  have vs : (2*v^2)%8=0 := by rw [Int.mul_emod 2, sq,Int.mul_emod v v];rcases V with h|h|h|h <;> norm_num [h]
  omega

variable {Q : DualPairQuadraticWitness} (B : Q.Chosen) (H : B.Bounds)

private theorem nonzero_conjugate {x y : ℝ} (eq : (y:ℂ)=Q.σ (x:ℂ)) (hx : x ≠ 0) : y ≠ 0 := by
  intro yy
  rw [yy,Complex.ofReal_zero] at eq
  exact ((_root_.map_ne_zero Q.σ).mpr (by exact_mod_cast hx)) eq.symm

include B H in
/-- Codegree four gives a norm-one positive unit with integral trace in
the forbidden open interval. -/
private theorem exclude_four (g : Q.S.g=4) : False := by
  let r := B.r
  let r' := r.gal Q.σ
  have z := (Q.S.small (Or.inr g) r.mult B.nv).resolve_left (fun h => by omega)
  have z' := (Q.S.small (Or.inr g) r'.mult (nonzero_conjugate (r.gal_v Q.σ) B.nv)).resolve_left (fun h => by omega)
  obtain ⟨_,v2,wrel,_,_⟩ := z
  obtain ⟨_,v2',wrel',_,_⟩ := z'
  have vfix : r.v=r'.v := fixed_root_one Q.σ (r.gal_v Q.σ).symm v2
  have nw : r.w ≠ r'.w := B.moved.resolve_left (not_not.mpr vfix)
  have k1 : H.k=1 := H.k_cases.resolve_right (fun h => by have := H.only_three h;omega)
  have m0 : Q.S.e ≠ 0 := by
    intro eq
    rw [eq] at wrel
    norm_num at wrel
    exact nw (fixed_root_one Q.σ (r.gal_w Q.σ).symm (by rcases wrel with h|h <;> rw [h] <;> norm_num))
  have prod := (distinct_quadratic_roots (m := 2*(Q.S.e:ℝ)) nw wrel wrel').2
  have order := B.ordered
  change 1+r'.v^2+2*r'.w^2 ≤ 1+r.v^2+2*r.w^2 at order
  have relation := upper_quadratic_root (by norm_num : (0:ℝ)<1)
    (by linarith only [order,v2,v2'] : r'.w^2 ≤ r.w^2) prod wrel
  have E' : B.E' = 2+2/|r.w|^2 := by
    change 1+r'.v^2+2*r'.w^2 = _
    have inv : r'.w^2=1/r.w^2 := (eq_div_iff (pow_ne_zero _ B.nw)).mpr (by nlinarith only [congrArg (·^2) prod])
    rw [v2',sq_abs,inv]; ring
  apply dualPair_codegree_four_excluded (m := |Q.S.e|) (z := H.z) (s := B.ratio) (w := |r.w|)
    (abs_pos.mpr m0) (abs_pos.mpr B.nw) ?_ ?_ (E' ▸ H.upper) ?_
  · simpa [abs_mul,Int.cast_abs,mul_assoc] using relation
  · simpa [k1] using H.lower
  · simpa [k1] using H.trace

include B H in
/-- At codegree three the signed near-group coefficient either vanishes, or
its two trace and norm equations give the impossible square modulo nine. -/
private theorem exclude_three (g : Q.S.g=3) : False := by
  let r := B.r
  let r' := r.gal Q.σ
  have z := (Q.S.small (Or.inl g) r.mult B.nv).resolve_right (fun h => by omega)
  have z' := (Q.S.small (Or.inl g) r'.mult (nonzero_conjugate (r.gal_v Q.σ) B.nv)).resolve_right (fun h => by omega)
  obtain ⟨_,w2,vrel,cd,e0,f2⟩ := z
  obtain ⟨_,w2',vrel',_,_,_⟩ := z'
  have wfix : r.w=r'.w := fixed_root_one Q.σ (r.gal_w Q.σ).symm w2
  have nv : r.v ≠ r'.v := B.moved.resolve_right (not_not.mpr wfix)
  have root := distinct_quadratic_roots (m := (Q.S.a:ℝ)) nv vrel vrel'
  have mass : B.E = 3+r.v^2 := by change 1+r.v^2+2*r.w^2= _; rw [w2];ring
  have mass' : B.E' = 3+r'.v^2 := by change 1+r'.v^2+2*r'.w^2= _; rw [w2'];ring
  have prod := root.2
  by_cases mzero : Q.S.a=0
  · have V : r.v^2=3 := by simpa [mzero] using vrel
    have V' : r'.v^2=3 := by simpa [mzero] using vrel'
    have norm := H.norm
    rw [←H.normD,mass,mass',V,V'] at norm
    have kn : H.k*H.n=36 := by exact_mod_cast (show (H.k:ℝ)*(H.n:ℝ)=36 by linarith only [norm])
    have A : (Q.O.e-Q.O.f)%2=1 := by
      have p := Q.traceParity
      change (Q.S.e-Q.S.f)%2=(Q.O.e-Q.O.f)%2 at p
      rw [e0] at p
      rcases (sq_eq_one_iff.mp f2) with hh|hh <;> rw [hh] at p <;> omega
    have T : (Q.O.c-Q.O.d)%2=0 := by
      have p := Q.selfParity
      change (Q.S.c-Q.S.d)%2=(Q.O.c-Q.O.d)%2 at p
      rw [cd,sub_self] at p
      omega
    have diff : Q.o.mass ≠ (Q.o.gal Q.σ).mass := by
      intro h
      exact Q.moved ((Q.o.gal_mass Q.σ).symm.trans (congrArg ((↑):ℝ→ℂ) h.symm))
    exact dualPair_codegree_three_zero_excluded diff Q.O.g_ge (odd_square_even_square A T)
      H.k_cases H.normD kn H.traceD H.recip
  · have N : B.E*B.E'=3*((Q.S.a:ℝ)^2+12) := by
      rw [mass,mass']
      nlinarith only [congrArg (·^2) root.1,congrArg (·^2) prod,prod]
    have EE' : B.E'=3+9/|r.v|^2 := by
      rw [mass',sq_abs]
      congr 1
      exact (eq_div_iff (pow_ne_zero _ B.nv)).mpr (by nlinarith only [congrArg (·^2) prod])
    have V : |r.v|^2=3+(|Q.S.a|:ℤ)*|r.v| := by
      have ord : B.E' ≤ B.E := B.ordered
      rw [mass,mass'] at ord
      simpa [Int.cast_abs] using upper_quadratic_root (by norm_num : (0:ℝ)<3)
        (by linarith only [ord] : r'.v^2 ≤ r.v^2) prod vrel
    have three : IsIntegral ℤ ((B.E:ℂ)/3) := by simpa [g] using B.repeated
    have eq : Q.σ ((B.E / 3 : ℝ):ℂ) = ((B.E'/3:ℝ):ℂ) := by
      simp only [Complex.ofReal_div,Complex.ofReal_ofNat,map_div₀,map_ofNat]
      exact congrArg (· / 3) (B.r.gal_mass Q.σ).symm
    obtain ⟨_,n,_,nn⟩ := Q.integers (z := B.E/3) (by
      rw [Complex.ofReal_div];exact Q.L.div_mem B.e_mem (Q.L.natCast_mem 3))
      (by simpa using three) eq
    have M : |Q.S.a|^2+12=3*n := by
      rw [sq_abs];apply Int.cast_injective (α := ℝ);push_cast
      nlinarith only [N,nn]
    let y := B.ratio
    let y' := B.E/Q.o.mass
    have σy : Q.σ (y:ℂ)=(y':ℂ) := B.ratio_gal.trans (Complex.ofReal_div _ _).symm
    have hmul : IsIntegral ℤ (((r.v*y:ℝ):ℂ)) := by rw [Complex.ofReal_mul];exact B.iv.mul B.ratio_integral
    have mem : ((r.v*y:ℝ):ℂ) ∈ Q.L := by rw [Complex.ofReal_mul];exact Q.L.mul_mem B.v_mem B.ratio_mem
    have σmul : Q.σ ((r.v*y:ℝ):ℂ) = ((r'.v*y':ℝ):ℂ) := by
      simp only [Complex.ofReal_mul,map_mul,σy,←r.gal_v]
      rfl
    obtain ⟨t,_,trxy,_⟩ := Q.integers mem hmul σmul
    have sprod : y*y'=(H.k:ℝ) := H.ratio_norm
    have tr : y+y'=(H.z:ℝ) := by
      have nn : y ≠ 0 := (show 0<y by
        rcases H.k_cases with h|h <;> have := H.lower <;> rw [h] at this <;> norm_num at this <;> linarith).ne'
      have tt := H.trace
      rw [←sprod,mul_div_cancel_left₀ _ nn] at tt
      exact tt.symm
    have yval : ((2*t-Q.S.a*H.z:ℤ):ℝ)=(r.v-r'.v)*(y-y') := by
      push_cast;rw [trxy,←root.1,←tr];ring
    have disc : (2*t-Q.S.a*H.z)^2=(|Q.S.a|^2+12)*(H.z^2-4*H.k) := by
      rw [sq_abs]
      apply Int.cast_injective (α := ℝ);push_cast
      push_cast at yval
      rw [yval,←root.1,←tr,←sprod, mul_pow]
      have a : (r.v-r'.v)^2=(r.v+r'.v)^2+12 := by nlinarith only [prod]
      rw [a];ring
    exact dualPair_codegree_three_positive_excluded (abs_pos.mpr mzero) M (abs_pos.mpr B.nv) V
      H.k_cases H.lower (EE' ▸ H.upper) H.trace disc

/-- No quadratic obstruction data can come from an unspherical category. -/
theorem impossible (Q : DualPairQuadraticWitness) : False := by
  obtain ⟨B⟩ := Q.exists_chosen
  obtain ⟨H⟩ := B.bounds
  rcases H.g_cases with three|four
  · exact exclude_three B H three
  · exact exclude_four B H four

end CatLib.RankFour.DualPairQuadraticWitness
