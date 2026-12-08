module

public import CatLib.FusionCategory.Center.TransferRepresentation
public import CatLib.FusionCategory.Center.Fusion

/-! # Irreducible complex representations of the fusion ring

The transfer basis extends each representation to the full endomorphism
algebra of the induced unit. Splitting this unit into simple summands
identifies an irreducible representation with one of its multiplicity
spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Extend a representation complex-linearly on the transfer basis. -/
def transferExtension (p : PivotalStructure C) (ρ : GrothendieckRing C →+* Module.End ℂ V) :
    (centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C)) →ₗ[ℂ] Module.End ℂ V :=
  (transferBasis p).constr ℂ (fun i => ρ (GrothendieckRing.of i.rep))

theorem transferExtension_simple (p : PivotalStructure C) (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (i : SimpleClass C) : transferExtension p ρ (transferEnd ℂ p i.rep) = ρ (GrothendieckRing.of i.rep) := by
  rw [← transferBasis_apply p i]
  exact (transferBasis p).constr_basis ℂ _ i

theorem transferExtension_obj (p : PivotalStructure C) (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (X : C) : transferExtension p ρ (transferEnd ℂ p X) = ρ (GrothendieckRing.of X) := by
  rw [transferEnd_sum_simples, GrothendieckRing.of_eq_sum_simples ℂ X]
  simp only [map_sum, map_nsmul, transferExtension_simple, natCast_zsmul]

theorem transferExtension_id (p : PivotalStructure C) (ρ : GrothendieckRing C →+* Module.End ℂ V) :
    transferExtension p ρ (𝟙 _) = 1 := by
  rw [← transferEnd_unit_rep p, transferExtension_simple,
    GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]

theorem transferExtension_comp (p : PivotalStructure C) (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (a b : centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C)) :
    transferExtension p ρ (a ≫ b) = transferExtension p ρ b * transferExtension p ρ a := by
  let T := transferBasis p
  let E := transferExtension p ρ
  have pair (i j : SimpleClass C) : E (T i ≫ T j) = E (T j)*E (T i) := by
    dsimp only [T,E]
    rw [transferBasis_apply, transferBasis_apply]
    rw [← transferEnd_tensor, transferExtension_obj, GrothendieckRing.of_tensor, map_mul]
    rw [transferExtension_simple,transferExtension_simple]
  have row (i : SimpleClass C) (b) : E (T i ≫ b) = E b*E (T i) := by
    rw [← T.sum_repr b]
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, pair, Finset.sum_mul, smul_mul_assoc]
  rw [← T.sum_repr a]
  change E _ = E _ * E _
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, row, Finset.mul_sum, mul_smul_comm]

/-- A nonzero map from a simple into a finite semisimple object splits. -/
theorem simple_map_retract {D : Type*} [Category* D] [Abelian D] {Z U : D} [Simple Z]
    (hU : IsFiniteSemisimple U) {f : Z ⟶ U} (nf : f ≠ 0) : ∃ t : U ⟶ Z, f ≫ t = 𝟙 Z := by
  classical
  obtain ⟨n,A,hA,⟨e⟩⟩ := hU
  let π (i : Fin n) := e.hom ≫ biproduct.π A i
  have existsComp : ∃ i, f ≫ π i ≠ 0 := by
    by_contra! all
    apply nf
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa only [Category.assoc, zero_comp] using all j
  obtain ⟨i,hi⟩ := existsComp
  let := hA i
  let := (isIso_iff_nonzero (f ≫ π i)).mpr hi
  exact ⟨π i ≫ inv (f ≫ π i),by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- Irreducibility over the complex numbers means that the matrices of the
simple basis objects have no proper nonzero common invariant subspace. -/
def IsIrreducibleFusionRepresentation (ρ : GrothendieckRing C →+* Module.End ℂ V) : Prop :=
  ∀ W : Submodule ℂ V, (∀ (i : SimpleClass C) v, v ∈ W → ρ (GrothendieckRing.of i.rep) v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Every nonzero irreducible complex representation is equivalent to the
transfer representation on the multiplicity space of a simple constituent
of the induced unit. -/
theorem irreducible_equiv_transfer [Nontrivial V] (p : PivotalStructure C)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∃ Z : Center C, ∃ _ : Simple Z,
      ∃ e : (Z ⟶ centralInductionObj ℂ (𝟙_ C)) ≃ₗ[ℂ] V, ∀ X s,
        e (s ≫ transferEnd ℂ p X) = ρ (GrothendieckRing.of X) (e s) := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let E := transferExtension p ρ
  obtain ⟨n,A,hA,⟨v⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) U
  let ι (i : Fin n) := biproduct.ι A i ≫ v.inv
  let π (i : Fin n) := v.hom ≫ biproduct.π A i
  have total : ∑ i, π i ≫ ι i = 𝟙 U := by
    simp only [π,ι,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π A _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  obtain ⟨w,nw⟩ := exists_ne (0 : V)
  have found : ∃ i, E (π i ≫ ι i) w ≠ 0 := by
    by_contra! none
    have eq := congrArg (fun x => E x w) total
    rw [map_sum,LinearMap.sum_apply,show E (𝟙 U) = 1 from transferExtension_id p ρ] at eq
    exact nw (by simpa [none] using eq.symm)
  obtain ⟨i,hi⟩ := found
  let := hA i
  let F : (A i ⟶ U) →ₗ[ℂ] V := ((LinearMap.applyₗ w).comp E).comp (Linear.leftComp ℂ U (π i))
  have action (s : A i ⟶ U) (a : U ⟶ U) : F (s ≫ a) = E a (F s) := by
    change E (π i ≫ s ≫ a) w = E a (E (π i ≫ s) w)
    rw [← Category.assoc,transferExtension_comp]
    rfl
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    by_contra ne
    obtain ⟨t,st⟩ := simple_map_retract (IsMultifusionCategory.semisimple (k := ℂ) U) ne
    have eq := action s (t ≫ ι i)
    rw [← Category.assoc,st,Category.id_comp,hs,map_zero] at eq
    exact hi eq
  have sur : Function.Surjective F := by
    have inv (j : SimpleClass C) (y : V) (hy : y ∈ LinearMap.range F) :
        ρ (GrothendieckRing.of j.rep) y ∈ LinearMap.range F := by
      obtain ⟨s,rfl⟩ := hy
      exact ⟨s ≫ transferEnd ℂ p j.rep, (action _ _).trans (by rw [transferExtension_simple])⟩
    rcases irr _ inv with zero|top
    · have hz : F (ι i) ∈ LinearMap.range F := ⟨_,rfl⟩
      rw [zero,Submodule.mem_bot] at hz
      exact (hi hz).elim
    · exact LinearMap.range_eq_top.mp top
  refine ⟨A i,hA i,LinearEquiv.ofBijective F ⟨inj,sur⟩,fun X s => ?_⟩
  change F _ = ρ (GrothendieckRing.of X) (F s)
  exact (action s _).trans (by rw [transferExtension_obj])

end CatLib.InducedUnit
