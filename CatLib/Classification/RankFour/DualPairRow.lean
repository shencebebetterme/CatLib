/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:17:56 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairMass
public import CatLib.Classification.RankFour.DualPairCharacterField
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Galois conjugates of the dual-invariant rows -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField

/-- An integral associative multiplication with the six dual-pair parameters. -/
structure PairForm where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  associative : DualPairEquations a b c d e f

namespace PairForm
variable (P : PairForm)

abbrev table {F : Type*} [Ring F] : Fin 4 → Fin 4 → Fin 4 → F := dualPairTable (P.a:F) P.b P.c P.d P.e P.f
abbrev g : ℤ := pairCodegree P.c P.d P.e P.f

/-- A character whose values on X and its dual agree. -/
def Row {F : Type*} [Field F] (v w : F) : Prop := ∀ i j : Fin 4,
  ![1,v,w,w] i * ![1,v,w,w] j = ∑ l, P.table i j l * ![1,v,w,w] l

theorem g_ge : 3 ≤ P.g := by
  have pp := pairCodegree_parity P.associative
  dsimp [g,pairCodegree]
  have nz : P.e-P.f ≠ 0 ∨ P.c-P.d ≠ 0 := by by_contra! h; simp_all
  rcases nz with n|n <;> nlinarith only [sq_pos_of_ne_zero n,sq_nonneg (P.c-P.d),sq_nonneg (P.e-P.f)]

theorem map_row {F G : Type*} [Field F] [Field G] (φ : F →+* G) {v w : F} (r : P.Row v w) :
    P.Row (φ v) (φ w) := by
  intro i j
  have vec (i : Fin 4) : φ ((![1,v,w,w] : Fin 4 → F) i) = ![1,φ v,φ w,φ w] i := by
    fin_cases i <;> simp [Matrix.cons_val]
  have coeff (i j k : Fin 4) : φ (P.table i j k) = (P.table i j k : G) := by
    dsimp only [table]
    rw [← dualPairTable_intCast, ← dualPairTable_intCast (F := G)]
    exact map_intCast φ _
  simpa only [map_mul,map_sum,coeff,vec] using congrArg φ (r i j)

theorem ofReal_row {v w : ℝ} (r : P.Row (v:ℂ) (w:ℂ)) : P.Row v w := by
  intro i j
  apply Complex.ofReal_injective
  have vec (i : Fin 4) : ((![1,v,w,w] i : ℝ) : ℂ) = ![1,(v:ℂ),(w:ℂ),(w:ℂ)] i := by fin_cases i <;> simp [Matrix.cons_val]
  have coeff (i j k : Fin 4) : ((P.table i j k : ℝ):ℂ) = P.table i j k := by
    dsimp only [table]
    rw [←dualPairTable_intCast,←dualPairTable_intCast (F := ℂ)]
    norm_cast
  simpa only [Complex.ofReal_mul,Complex.ofReal_sum,coeff,vec] using r i j

theorem real_row {v w : ℂ} (r : P.Row v w) : P.Row v.re w.re ∧ (v.re:ℂ)=v ∧ (w.re:ℂ)=w := by
  obtain ⟨hv,hw⟩ := dualPair_row_real r
  have v' := Complex.conj_eq_iff_re.mp hv
  have w' := Complex.conj_eq_iff_re.mp hw
  exact ⟨P.ofReal_row (by rw [v',w']; exact r),v',w'⟩

/-- The ordinary and signed quadratic pairs both obey the same reciprocal law. -/
theorem reciprocal {v w v' w' : ℝ} (r : P.Row v w) (r' : P.Row v' w')
    (ne : v ≠ v' ∨ w ≠ w') : 1/(1+v^2+2*w^2)+1/(1+v'^2+2*w'^2)+2/(P.g:ℝ)=1 := by
  have o := dualPair_real_orthogonal r r' ne
  have orth {y z : ℝ} (h : P.Row y z) : 1+((P.c:ℝ)-P.d)*y+((P.e:ℝ)-P.f)*z=0 := by
    have l := h 2 2; have m := h 2 3
    norm_num [table,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] at l m
    linear_combination l-m
  simpa [g,pairCodegree] using dualPair_reciprocal o (orth r) (orth r')

/-- If the repeated codegree is three or four, an arbitrary real row has one
dimension equal to a sign. This applies even when its Galois conjugate changes
the signs of some coordinates. -/
theorem small (h : P.g = 3 ∨ P.g = 4) {v w : ℝ} (r : P.Row v w) (nv : v ≠ 0) :
    (P.g = 3 ∧ w^2=1 ∧ v^2=3+(P.a:ℝ)*v ∧ P.c=P.d ∧ P.e=0 ∧ P.f^2=1) ∨
    (P.g = 4 ∧ v^2=1 ∧ w^2=1+2*(P.e:ℝ)*w ∧ P.c-P.d ≠ 0 ∧ P.e=P.f) := by
  have yy := r 1 1
  have yx := r 1 2
  have xx := r 2 2
  have xz := r 2 3
  norm_num [table,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] at yy yx xx xz
  have orth : 1+((P.c:ℝ)-P.d)*v+((P.e:ℝ)-P.f)*w=0 := by linear_combination xx-xz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.associative
  have s := pairCodegree_parity P.associative
  have interval {z : ℤ} (hz : z^2 ≤ 2) : z = -1 ∨ z = 0 ∨ z = 1 := by
    by_contra! contra
    rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with lo|hi
    · nlinarith only [hz,mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ -z by omega)]
    · nlinarith only [hz,mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) hi]
  have hg : (P.e-P.f)^2+2*(P.c-P.d)^2 ≤ 2 := by
    rcases h with k|k <;> dsimp [g,pairCodegree] at k <;> omega
  have A : P.e-P.f = -1 ∨ P.e-P.f = 0 ∨ P.e-P.f = 1 := interval (by nlinarith only [hg,sq_nonneg (P.c-P.d)])
  have T : P.c-P.d = -1 ∨ P.c-P.d = 0 ∨ P.c-P.d = 1 := interval (by nlinarith only [hg,sq_nonneg (P.e-P.f)])
  have rel : ((P.e-P.f)^2=1 ∧ P.c=P.d) ∨ ((P.c-P.d)^2=1 ∧ P.e=P.f) := by
    rcases A with q|q|q <;> rcases T with t|t|t <;> simp [q,t] at s hg ⊢ <;> omega
  rcases rel with ⟨q,cd⟩|⟨t,ef⟩
  · have ex : P.e=0 ∧ P.f^2=1 := by
      have n : P.e-P.f = -1 ∨ P.e-P.f = 1 := by
        rcases A with r|r|r <;> simp_all
      rcases n with n|n <;>
        constructor <;> nlinarith only [h₄,congrArg (·^2) cd,congrArg (·^2) n,n,
          congrArg (fun x => x*(P.e+P.f)) n]
    have dz : P.d=0 := by
      have z : P.d*(P.e-P.f)=0 := by rw [cd] at h₃; linarith only [h₃]
      exact (mul_eq_zero.mp z).resolve_right (fun h => by rw [h] at q; contradiction)
    have cz : P.c=0 := cd.trans dz
    have wo : ((P.e:ℝ)-P.f)*w = -1 := by rw [cd] at orth; linarith only [orth]
    have sq : ((P.e:ℝ)-P.f)^2=1 := by exact_mod_cast q
    have wsq : w^2 = 1 := by have eq := congrArg (·^2) wo; rw [mul_pow,sq,one_mul] at eq; exact eq.trans (by norm_num)
    have bw : (P.b:ℝ) = w := by
      rw [cz,dz] at yx
      norm_num at yx
      apply mul_left_cancel₀ nv
      nlinarith only [yx]
    left
    refine ⟨?_,wsq,?_,cd,ex⟩
    · simp [g,pairCodegree,cd,q]
    · rw [bw] at yy; nlinarith only [yy,wsq]
  · have o : ((P.c:ℝ)-P.d)*v = -1 := by rw [ef] at orth; linarith only [orth]
    have sq : ((P.c:ℝ)-P.d)^2=1 := by exact_mod_cast t
    have vsq : v^2=1 := by have e := congrArg (·^2) o; rw [mul_pow,sq,one_mul] at e; exact e.trans (by norm_num)
    have dn : P.c-P.d ≠ 0 := by intro hh; simp [hh] at t
    have val : (P.d:ℝ)*v=1 := by
      have c0 : P.c = 0 := by
        rcases T with h|h|h
        · nlinarith only [h₄,congrArg (·^2) ef,h,congrArg (fun x => x*(P.c+P.d)) h]
        · exact (dn h).elim
        · nlinarith only [h₄,congrArg (·^2) ef,h,congrArg (fun x => x*(P.c+P.d)) h]
      rw [c0] at o
      norm_num at o
      nlinarith only [o]
    right
    refine ⟨?_,vsq,?_,dn,ef⟩
    · simp [g,pairCodegree,ef,t]
    · rw [ef] at xx ⊢
      nlinarith only [xx,val]


/-- A dual-invariant row on the six-parameter table. -/
structure RealRow (P : PairForm) where
  v : ℝ
  w : ℝ
  mult : P.Row v w

namespace RealRow
variable {P : PairForm} (r : RealRow P)

/-- Formal codegree of a real row. -/
def mass : ℝ := 1+r.v^2+2*r.w^2

theorem one_lt_mass (h : r.v ≠ 0) : 1 < r.mass := by
  dsimp [mass]
  nlinarith only [sq_pos_of_ne_zero h,sq_nonneg r.w]

/-- Complex automorphisms preserve the two real coordinates of a row. -/
def gal (σ : ℂ ≃+* ℂ) : RealRow P :=
  let h := P.map_row (σ.toRingHom.comp Complex.ofRealHom) r.mult
  ⟨(σ (r.v:ℂ)).re,(σ (r.w:ℂ)).re,(P.real_row h).1⟩

theorem gal_v (σ : ℂ ≃+* ℂ) : ((r.gal σ).v:ℂ) = σ (r.v:ℂ) :=
  (P.real_row (P.map_row (σ.toRingHom.comp Complex.ofRealHom) r.mult)).2.1

theorem gal_w (σ : ℂ ≃+* ℂ) : ((r.gal σ).w:ℂ) = σ (r.w:ℂ) :=
  (P.real_row (P.map_row (σ.toRingHom.comp Complex.ofRealHom) r.mult)).2.2

theorem gal_mass (σ : ℂ ≃+* ℂ) : ((r.gal σ).mass:ℂ) = σ (r.mass:ℂ) := by
  simp [mass,gal_v,gal_w,map_ofNat]

theorem reciprocal (r' : RealRow P) (ne : r.v ≠ r'.v ∨ r.w ≠ r'.w) :
    1/r.mass+1/r'.mass+2/(P.g:ℝ)=1 := P.reciprocal r.mult r'.mult ne

theorem mass_mem (L : IntermediateField ℚ ℂ) (hv : (r.v:ℂ) ∈ L) (hw : (r.w:ℂ) ∈ L) :
    (r.mass:ℂ) ∈ L := by
  dsimp [mass]; push_cast
  exact L.add_mem (L.add_mem L.one_mem (L.pow_mem hv 2)) (L.mul_mem (L.natCast_mem 2) (L.pow_mem hw 2))

theorem moved_coordinates (L : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ) {D : ℂ}
    (gen : L=IntermediateField.adjoin ℚ {(r.v:ℂ),(r.w:ℂ)}) (hm : D ∈ L) (move : σ D ≠ D) :
    r.v ≠ (r.gal σ).v ∨ r.w ≠ (r.gal σ).w := by
  subst L
  let L := IntermediateField.adjoin ℚ {(r.v:ℂ),(r.w:ℂ)}
  by_contra! eq
  let f := σ.toRatAlgEquiv.toAlgHom.comp L.val
  have maps : f = L.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro y hy
    change σ y = y
    rcases Set.mem_insert_iff.mp hy with hv|hw
    · rw [hv]
      exact (r.gal_v σ).symm.trans (congrArg ((↑):ℝ → ℂ) eq.1.symm)
    · have val : y = (r.w:ℂ) := hw
      rw [val]
      exact (r.gal_w σ).symm.trans (congrArg ((↑):ℝ → ℂ) eq.2.symm)
  exact move (DFunLike.congr_fun maps (⟨D,hm⟩ : L))

end RealRow

end PairForm
end CatLib.RankFour
