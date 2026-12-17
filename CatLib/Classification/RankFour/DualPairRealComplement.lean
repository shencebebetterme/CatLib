/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:38:04 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairRow

/-! # The two real character rows of a dual-pair table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.PairForm.RealRow

variable {P : PairForm} (r : RealRow P)

/-- The complementary coordinates are the regular traces after subtracting
the nonreal pair and the given real character. -/
def complementaryV : ℝ := P.a + 2*(P.d:ℝ)-r.v

def complementaryW : ℝ := P.b + (P.e:ℝ)+P.f-r.w

def complementaryMass : ℝ := 1+r.complementaryV^2+2*r.complementaryW^2

private theorem equations :
    1+r.v*r.complementaryV+2*r.w*r.complementaryW=0 ∧
    1+((P.c:ℝ)-P.d)*r.v+((P.e:ℝ)-P.f)*r.w=0 ∧
    1+((P.c:ℝ)-P.d)*r.complementaryV+((P.e:ℝ)-P.f)*r.complementaryW=0 := by
  have yy := r.mult 1 1
  have xx := r.mult 2 2
  have xz := r.mult 2 3
  norm_num [PairForm.table,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] at yy xx xz
  obtain ⟨a,b,_,d⟩ := P.associative
  have A' : (P.a:ℝ)*P.c-P.b^2+2*P.b*P.e-P.c^2-P.d^2+1=0 := by exact_mod_cast a
  have B' : (P.a:ℝ)*P.d-P.b^2+P.b*P.e+P.b*P.f-2*P.c*P.d=0 := by exact_mod_cast b
  have D' : -(P.c:ℝ)^2+P.d^2-P.e^2+P.f^2-1=0 := by exact_mod_cast d
  dsimp [complementaryV,complementaryW]
  exact ⟨by linear_combination -yy-2*xx,by linear_combination xx-xz,
    by linear_combination A'-B'-D'-xx+xz⟩

/-- Reciprocal mass after removing the repeated nonreal codegree. -/
theorem complementary_reciprocal :
    1/r.mass + 1/r.complementaryMass + 2/(P.g:ℝ) = 1 :=
  by simpa [mass,complementaryMass,PairForm.g,pairCodegree] using
       dualPair_reciprocal (r.equations).1 (r.equations).2.1 (r.equations).2.2

theorem complementary_one_lt : 1<r.complementaryMass := by
  have h := (r.equations).1
  dsimp [complementaryMass]
  by_cases zero : r.complementaryV=0
  · have ne : r.complementaryW≠0 := by rintro hn; simp [zero,hn] at h
    nlinarith only [sq_pos_of_ne_zero ne,sq_nonneg r.complementaryV]
  · nlinarith only [sq_pos_of_ne_zero zero,sq_nonneg r.complementaryW]

/-- The sum of the two real codegrees is an integer. The cross terms in
the squared traces cancel by the orthogonality of the two rows. -/
theorem sum_masses : r.mass+r.complementaryMass =
    (4+(P.a+2*P.d)^2+2*(P.b+P.e+P.f)^2 : ℤ) := by
  have orth := r.equations.1
  dsimp [mass,complementaryMass,complementaryV,complementaryW] at *
  push_cast
  linear_combination -2*orth

/-- Every dual-invariant character different from r has the complementary
coordinates. The two orthogonality equations already determine it. -/
theorem equal_or_complementary (s : RealRow P) :
    (s.v=r.v ∧ s.w=r.w) ∨ (s.v=r.complementaryV ∧ s.w=r.complementaryW) := by
  by_cases same : s.v=r.v ∧ s.w=r.w
  · exact Or.inl same
  right
  let t : ℝ := P.c - (P.d:ℝ)
  let A : ℝ := P.e - (P.f:ℝ)
  have s₁ := dualPair_real_orthogonal r.mult s.mult (by tauto)
  have s₂ : 1+t*s.v+A*s.w=0 := s.equations.2.1
  have r₁ := r.equations.1
  have r₂ : 1+t*r.complementaryV+A*r.complementaryW=0 := r.equations.2.2
  have nz : r.v*A-2*r.w*t≠0 := by
    intro h
    have tv : t=r.v := by linear_combination t*r₁-r.v*r₂+h*r.complementaryW
    have Aw : A=2*r.w := by linear_combination A*r₁-2*r.w*r₂-h*r.complementaryV
    have eq : 1+t*r.v+A*r.w=0 := r.equations.2.1
    rw [tv,Aw] at eq
    nlinarith only [eq,sq_nonneg r.v,sq_nonneg r.w]
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination A*(s₁-r₁)-2*r.w*(s₂-r₂)
  · apply mul_left_cancel₀ nz
    linear_combination r.v*(s₂-r₂)-t*(s₁-r₁)

end CatLib.RankFour.PairForm.RealRow
