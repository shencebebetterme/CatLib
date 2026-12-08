module

public import CatLib.FusionCategory.Center.InductionPairedDimension
public import CatLib.FusionCategory.Center.RegularTrace
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The center of a fusion category of nonzero global dimension

The Drinfeld trace of the regular multiplication on the induced unit splits the
central adjunction unit when the global dimension is nonzero (EGNO, §9.3).
This splitting criterion also applies in positive characteristic.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

theorem fusion_of_dimension_ne_zero
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0) : IsFusionCategory k (Center C) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let A := centralInductionObj k (𝟙_ C)
  rw [← induction_unit_drinfeld_dimension k s] at hn
  have z : (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0 := by
    intro he
    have e := congrArg Center.Hom.f he
    change (leftQuantumTrace ((drinfeldIso A).hom.f)).asHom = 0 at e
    rw [centerDrinfeldIso_underlying] at e
    exact hn (by unfold quantumDimension; rw [show leftQuantumTrace (centerDrinfeld A) = 0 from End.ext e, map_zero])
  obtain ⟨m, hm⟩ := induction_left_unit (C := C) k
  obtain ⟨f, hf⟩ := regular_trace_unit (drinfeldIso A).hom (inductionUnit (C := C) k) m hm
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have : IsIso (inductionUnit (C := C) k ≫ f) := (isIso_iff_nonzero _).mpr (hf ▸ z)
  exact centerFusion_of_split k (IsSplitMono.mk' ⟨f ≫ inv (inductionUnit k ≫ f), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩)

end CatLib.FusionCenter
