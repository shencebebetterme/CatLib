/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:34:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.KummerCharacters

/-! # Inertia fixes all ratios of roots in the same scale
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k K E U : Type} [Field k] [Field K] [Algebra k K] [Fintype E] [Field U]
    {a y : E → Kˣ} {L : IntermediateField k K} {n m : ℕ}
    {f : ∀ i, Flag k (values a) i n} {i : Choice E} {Z : Set E} {c : E → k}
variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [IsAlgClosed k]
    {g h : Gal(K/(fieldOf k a))} (A : Layer m a y L f)
variable {j : k →+* U} {ψ : charts (weight a) L i →+* U}

include A in
theorem Layer.fix_unit (z : Kˣ) (pow : z.val ^ m ∈ fieldOf k a)
    (v : Center a L i Z c j ψ) (u : FixesPoint ψ g)
    (x : charts (weight a) L i) (val : x.val = z.val) (nz : ψ x ≠ 0) :
    g z.val = z.val := by
  obtain ⟨b,e⟩ := scalar_of_pow_one (k := k) A.pos (ratio_torsion _ pow g)
  let w : charts (weight a) L i := ⟨algebraMap k K b,A.base i ((affine k _ i).algebraMap_mem _)⟩
  have q : g x.val = (w * x).val := by
    change g x.val = algebraMap k K b * x.val
    rw [val,e,div_mul_cancel₀ _ z.ne_zero]
  have d : j b = 1 := by
    apply mul_right_cancel₀ nz
    rw [← v.scalar b w rfl,← map_mul,← u _ _ q,one_mul]
  have : b = 1 := j.injective (d.trans (map_one j).symm)
  exact (div_eq_one_iff_eq z.ne_zero).mp (e.symm.trans (by rw [this,map_one]))

theorem Layer.phase_block (v : Center a L i Z c j ψ) (u : FixesPoint ψ g)
    (s : Block E) {b : E} (hb : b ∈ s.val) (same : (i s).val ∈ Z ↔ b ∈ Z) :
    A.phase (i s).val g = A.phase b g := by
  let d := (i s).val
  let w := y d / y b
  let z : charts (weight a) L i := ⟨(a d / a b).val,A.ratios i s b hb⟩
  let x : charts (weight a) L i := ⟨w.val,A.unroot i d b z.2⟩
  have nz : ψ x ≠ 0 := by
    intro ha
    have p : x ^ m = z := Subtype.ext (ratio_power A.root d b)
    have q : ψ z = 0 := by rw [← p,map_pow,ha,zero_pow A.pos.ne']
    rw [v.ratio s b hb z rfl,leadingRatio,ite_eq_right (fun l => l.2 (same.mp l.1))] at q
    exact (map_ne_zero j).mpr (div_ne_zero (v.nonzero _) (v.nonzero _)) q
  apply (A.phase_same _ _ _).mpr
  apply A.fix_unit w _ v u x rfl nz
  rw [Units.val_div_eq_div_val,div_pow]
  exact (fieldOf k a).div_mem (A.root_mem _) (A.root_mem _)

theorem Layer.phase_scale (v : Center a L i Z c j ψ) (u : FixesPoint ψ g)
    {b d : E} (same : d ∈ Z ↔ b ∈ Z) :
    A.phase d g = A.phase b g := by
  let s : Block E := ⟨{d,b},by simp⟩
  have m : (i s).val = d ∨ (i s).val = b := (i s).2
  have e : (i s).val ∈ Z ↔ d ∈ Z := by
    rcases m with h|h
    · rw [h]
    rw [h,same]
  exact (A.phase_block v u s (b := d) (by simp [s]) e).symm.trans
    (A.phase_block v u s (b := b) (by simp [s]) (e.trans same))

omit [Algebra.IsAlgebraic (fieldOf k a) K] in
theorem Layer.phase_constant {b : E} (one : a b = 1) :
    A.phase b g = 1 := by
  obtain ⟨d,e⟩ := scalar_of_pow_one (k := k) (z := (y b).val) A.pos (by
    rw [← Units.val_pow_eq_pow_val,A.root,one]; rfl)
  exact (rootChar_one _ _ _ _).mpr (fixes (e ▸ (fieldOf k a).algebraMap_mem d) g)


/-- The distinguished form lies in the other scale from the constant form. -/
def Crosses (a : E → Kˣ) (Z : Set E) (d : E) : Prop :=
  ∃ b, a b = 1 ∧ ¬(d ∈ Z ↔ b ∈ Z)

theorem Layer.phases (v : Center a L i Z c j ψ) (u : FixesPoint ψ g)
    {d : E} (cross : Crosses a Z d) (e : A.phase d g = 1) :
    ∀ b, A.phase b g = 1 := by
  obtain ⟨t,one,sep⟩ := cross
  intro b
  by_cases h : b ∈ Z ↔ d ∈ Z
  · exact (A.phase_scale v u h).trans e
  have p : b ∈ Z ↔ t ∈ Z := by tauto
  exact (A.phase_scale v u p).trans (A.phase_constant one)

theorem Layer.inertia_injective (v : Center a L i Z c j ψ) (u : FixesPoint ψ g)
    {d : E} (cross : Crosses a Z d) (e : A.phase d g = 1) :
    ∀ z ∈ L, g z = z := by
  have fix (b) : g (y b).val = (y b).val :=
    (rootChar_one _ _ _ _).mp (A.phases v u cross e b)
  have axes_fix (b) : g (values (axes f y i) b) = values (axes f y i) b := by
    rw [values,axes,Flag.coord,Units.val_div_eq_div_val,map_div₀,fix,fix]
  obtain ⟨t,ht⟩ := extend_base g axes_fix
  intro z m
  rw [← ht]
  exact A.free i U ψ t (fun b a q => u _ _ ((ht _).symm.trans q)) _ m

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
