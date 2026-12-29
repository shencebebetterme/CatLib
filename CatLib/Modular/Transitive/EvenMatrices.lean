/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:11:43 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenRibbon
public import CatLib.Modular.JointObstruction

/-! # A joint matrix test for odd-level adjoint SU(2)

A single primitive root determines both matrices. Since the order is
odd, taking a square root among roots of this order is exponentiation.
The parameter can therefore be read directly from the diagonal at
spin one. No primality of the conductor is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter SlTwo SlTwo.SU2 Transitive
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} {I : Type*} {z : ℂ}
local notation "J" => Fin (k / 2 + 1)

namespace ModularDatum
variable {e : Fin (k/2+1) ≃ I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- Raw matrix entries on the integral spins of the specified level.
T is the diagonal of inverse twists. -/
structure EvenEntries (k : ℕ) (e : Fin (k/2+1) ≃ I) (S : Matrix I I ℂ)
    (T : I → ℂ) (z : ℂ) : Prop where
  primitive : IsPrimitiveRoot z (k+2)
  link (i j : Fin (k/2+1)) : S (e i) (e j) =
    EvenRows.bracket (z ^ ((k+3)/2)) ((2*i.val+1)*(2*j.val+1))
  diagonal (i : Fin (k/2+1)) : T (e i) = z ^ (i.val*(i.val+1))

namespace EvenEntries

theorem parameter (h : EvenEntries k e S T z) (odd : k % 2 = 1) (pos : 3 ≤ k) :
    z = T (e ⟨1, by omega⟩) ^ ((k+3)/2) := by
  rw [h.diagonal]
  change z = (z ^ 2) ^ ((k+3)/2)
  exact (EvenRows.square_root_of_square odd h.primitive).symm

section Profile
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C}

theorem profile_link (P : Profile r k z) (odd : k % 2 = 1) (i j : J) :
    r.sMatrix ℂ (P.label i) (P.label j) =
      EvenRows.bracket (z ^ ((k+3)/2)) ((2*i.val+1)*(2*j.val+1)) := by
  rw [P.link]
  apply EvenRows.bracket_eq_of_sq_eq_sq
  · rw [EvenRows.square_root odd P.primitive, ← map_pow, P.phase_eq]
  · exact Odd.mul (show Odd (2*i.val+1) from ⟨_,rfl⟩) ⟨_,rfl⟩

theorem of_table (odd : k % 2 = 1) (pos : 3 ≤ k)
    (r : RibbonStructure C) (f : I ≃ SimpleClass C)
    (ht : categoryTable ℂ (e.trans f) = evenTable k)
    (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
    (hT : ∀ i, twistScalar ℂ r (f i) = (T i)⁻¹) :
    ∃ w, EvenEntries k e S T w := by
  obtain ⟨w,P,h⟩ := even_profile odd pos _ ht r
  refine ⟨w,P.primitive,?_,?_⟩
  · intro i j
    rw [← hs]
    simpa only [h,Equiv.trans_apply] using profile_link P odd i j
  · intro i
    apply inv_injective
    rw [← hT]
    simpa only [h,Equiv.trans_apply] using P.twist_eq i

end Profile

/-- The required category is the appropriate scalar conjugate of the
actual even SU(2) category. The primitive root specifies that conjugate
on the conductor field. -/
theorem realizes [Fintype I] [DecidableEq I] (h : EvenEntries k e S T z) (odd : k % 2 = 1) :
    JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (evenTable k i j m : ℂ) := by
  obtain ⟨σ,hσ⟩ := (phase_primitive k).exists_aut h.primitive
  let Q := evenModel k σ
  let := BraidedFusionCategory.ofExisting ℂ Q.C
  let := Fintype.ofEquiv J Q.labels
  let P : Profile Q.ribbon k z :=
    ⟨Q.labels, ((evenTable_laws k).simple_labels ℂ Q.labels Q.table_eq).1,
      Q.table_eq,σ,hσ,evenModel_dim σ,evenModel_twist σ⟩
  let f := e.symm.trans P.label
  have hu : f (e 0) = fusionUnitClass ℂ := by simp [f,P.unit]
  have hm := Q.ribbon.isModular_of_isMugerNondegenerate ℂ (evenModel_nondegenerate σ odd)
  have hs (i j : I) : Q.ribbon.sMatrix ℂ (f i) (f j) = S i j := by
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply, profile_link P odd, h.link]
  refine ⟨⟨Q.C, inferInstance, inferInstance, Q.ribbon, f, hm, hu, hs, ?_⟩,
    (matrixMultiplicity_iff_table Q.ribbon hm f hu hs e (evenTable k)).mpr ?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply, P.twist_eq, h.diagonal]
  · rw [show e.trans f = P.label by ext; simp [f]]
    exact P.table

end EvenEntries

variable [Fintype I] [DecidableEq I]

/-- Necessity and sufficiency for the simultaneous matrix pair and the
given even fusion table, with the latter read directly from S. -/
theorem jointRealizable_even_iff (odd : k % 2 = 1) (pos : 3 ≤ k) :
    (JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (evenTable k i j m : ℂ)) ↔
    EvenEntries k e S T (T (e ⟨1, by omega⟩) ^ ((k+3)/2)) := by
  constructor
  · rintro ⟨⟨C,c,b,r,f,hm,hu,hs,ht⟩,hN⟩
    let := Fintype.ofEquiv I f
    obtain ⟨w,h⟩ := EvenEntries.of_table odd pos r f
      ((matrixMultiplicity_iff_table r hm f hu hs e _).mp hN) hs ht
    rw [← h.parameter odd pos]
    exact h
  · exact fun h => h.realizes odd

end ModularDatum
end CatLib
