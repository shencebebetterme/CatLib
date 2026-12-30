/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:16:51 +08:00
-/
module

public import CatLib.FusionCategory.EtaleDecomposition
public import CatLib.FusionCategory.Symmetric.EtaleSplitting

/-! # Parity of an étale algebra

In a symmetric fusion category, a nonzero map to an étale algebra forces
every symmetric power of its source to be nonzero. In particular the
algebra belongs to the Tannakian neutral component of any parity that
makes the corrected symmetry positive.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits RightModules FusionCenter
open scoped CategoryTheory.Obj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A X : C} [MonObj A]

/-- A nonzero map to a connected étale algebra splits the free unit
off the free object, by the simplicity of the regular module. -/
theorem IsConnectedEtaleAlgebraObject.retract_free_of_hom [BraidedCategory C]
    (a : IsConnectedEtaleAlgebraObject k A) (f : X ⟶ A) (hf : f ≠ 0) :
    Nonempty (Retract ((rightModuleMonad A).free.obj (𝟙_ C))
      ((rightModuleMonad A).free.obj X)) := by
  let e := LinearAdjunction.homEquiv k (rightModuleMonad A).adj X (regular A)
  have ne : e f ≠ 0 := fun h => hf (e.map_eq_zero_iff.mp h)
  let := simple_regular_of_finrank_one k A (semisimple_of_fusion k a.1.2 _) a.2
  let := epi_of_nonzero_to_simple ne
  let := (semisimple_of_fusion k a.1.2 _).isSplitEpi (e f)
  exact ⟨(Retract.ofIso (freeUnitIsoRegular A)).trans ⟨section_ (e f),e f,by simp⟩⟩

variable [IsAlgClosed k] [CharZero k] [SymmetricCategory C]

/-- The symmetric power test still works for a disconnected algebra:
a nonzero map has a nonzero projection to some connected factor. -/
theorem IsEtaleAlgebraObject.symmetrizer_ne_zero_of_hom
    (a : IsEtaleAlgebraObject A) (f : X ⟶ A) (hf : f ≠ 0) :
    ∀ n, symmetrizer k X n ≠ 0 := by
  obtain ⟨n,V,m,e,h⟩ := a.exists_connected_decomposition k
  obtain ⟨i,hi⟩ : ∃ i, f ≫ e.hom ≫ biproduct.π V i ≠ 0 := by
    by_contra! z
    apply hf
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, z, zero_comp, zero_comp]
  exact (symmetrizer_ne_zero_iff_etale_split k X).mpr
    ⟨V i,m i,(h i).1,(h i).1.retract_free_of_hom k _ hi⟩

/-- All étale algebras are even for a positive sign correction. -/
theorem Parity.etale_neutral [Fintype (SimpleClass C)] (p : Parity C)
    (hp : letI := p.koszul k; IsPositiveSymmetricOver k C) (a : IsEtaleAlgebraObject A) :
    (p.grading k).neutralClasses.property A := by
  rintro i ⟨f,hf⟩
  rcases Int.units_eq_one_or ((p.grading k).degree i) with h | h
  · exact h
  change (p.exists_sign k i).choose = -1 at h
  have neg := (p.exists_sign k i).choose_spec
  rw [h] at neg
  obtain ⟨n,z⟩ := p.symmetrizer_zero_of_odd k hp i.rep (by simpa using neg)
  exact (a.symmetrizer_ne_zero_of_hom k f hf n z).elim

end CatLib
