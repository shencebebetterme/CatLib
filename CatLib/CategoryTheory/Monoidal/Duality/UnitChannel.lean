/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:12:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.WeakContraction
public import Mathlib.CategoryTheory.Preadditive.Schur
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Rigidity detected by the unit channel of a weak coevaluation -/

@[expose] public section
noncomputable section
namespace CatLib.WeakRigidity
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] (W : WeakRigidity C) (X : C)
local notation "D" => W.dual.functor.obj (Opposite.op X)
set_option backward.isDefEq.respectTransparency false

/-- Right rigidity identifies the chosen weak dual with the right dual.
The comparison carries one coevaluation to the other. -/
theorem coevaluation_compare [HasRightDual X] :
    weakCoevaluation (W.represents X) =
      η_ X (Xᘁ) ≫ X ◁ ((W.represents X).uniqueUpToIso (rigidWeakDual X)).inv := by
  let i := (W.represents X).uniqueUpToIso (rigidWeakDual X)
  have h : (rigidWeakDual X).homEquiv i.inv = weakCoevaluation (W.represents X) := by
    exact (rigidWeakDual X).homEquiv.apply_symm_apply _
  rw [← h]
  change tensorLeftHomEquiv _ X _ _ ((ρ_ _).hom ≫ i.inv) = _
  dsimp [tensorLeftHomEquiv, i]
  monoidal

/-- Essential surjectivity of weak duality upgrades right rigidity to
two-sided rigidity without using a braiding. -/
@[instance_reducible] def leftDualOfRightRigid [RightRigidCategory C] (Y : C) :
    HasLeftDual Y := by
  let Z := (W.dual.inverse.obj Y).unop
  let i : Y ≅ Zᘁ := (W.dual.counitIso.app Y).symm ≪≫
    (W.represents Z).uniqueUpToIso (rigidWeakDual Z)
  exact { leftDual := Z, exact := exactPairingCongrRight i }

variable [Abelian C] [MonoidalPreadditive C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Projecting onto the unit channel detects every nonzero projection
when the object has a genuine right dual. -/
theorem projectedCup_ne_zero [HasRightDual X] (p : D ⊗ X ⟶ 𝟙_ C) (hp : p ≠ 0) :
    W.projectedCup X p ≠ 0 := by
  let i := (W.represents X).uniqueUpToIso (rigidWeakDual X)
  have eqn (f : D ⊗ X ⟶ 𝟙_ C) : W.projectedCup X f =
      tensorRightHomEquiv D X (Xᘁ) (𝟙_ C) f ≫ (λ_ _).hom ≫ i.inv := by
    unfold projectedCup
    rw [W.coevaluation_compare]
    calc
      _ = (ρ_ D).inv ≫ D ◁ η_ X (Xᘁ) ≫ (α_ D X (Xᘁ)).inv ≫
          ((D ⊗ X) ◁ i.inv ≫ f ▷ D) ≫ (λ_ D).hom := by dsimp [i]; monoidal
      _ = _ := by rw [whisker_exchange]; dsimp [tensorRightHomEquiv]; monoidal
  intro hz
  apply hp
  apply (tensorRightHomEquiv D X (Xᘁ) (𝟙_ C)).injective
  apply (cancel_mono ((λ_ (Xᘁ)).hom ≫ i.inv)).mp
  rw [← eqn, ← eqn, hz]
  simp [projectedCup, monoidalComp]

omit [MonoidalPreadditive C] in
/-- A nonzero projected cup is invertible on a simple channel. Normalize
the projection by its inverse to recover the contraction identity. -/
theorem contraction_of_projectedCup [Simple X] (p : D ⊗ X ⟶ 𝟙_ C)
    (h : W.projectedCup X p ≠ 0) : ∃ e, W.ContractsCup X e := by
  let f := W.projectedCup X p
  let g := W.dual.functor.preimage f
  have hg : g.unop ≠ 0 := by
    intro e
    apply h
    rw [show W.projectedCup X p = W.dual.functor.map (g.unop.op) by simp [g, f], e]
    simp
  have : IsIso g.unop := isIso_of_hom_simple hg
  have : IsIso g := inferInstanceAs (IsIso g.unop.op)
  have : IsIso f := by
    rw [show f = W.dual.functor.map g by simp [g]]
    infer_instance
  refine ⟨inv f ▷ X ≫ p, (W.contractsCup_iff_projectedCup X _).mpr ?_⟩
  calc
    _ = (ρ_ D).inv ≫ (D ◁ weakCoevaluation (W.represents X) ≫ inv f ▷ (X ⊗ D)) ≫
        (α_ D X D).inv ≫ p ▷ D ≫ (λ_ D).hom := by unfold projectedCup; monoidal
    _ = inv f ≫ W.projectedCup X p := by rw [whisker_exchange]; unfold projectedCup; monoidal
    _ = 𝟙 _ := IsIso.inv_hom_id f

/-- A double-dual identification gives a nonzero unit summand in the
dual pair of a simple object. This constructs the required projection
before knowing rigidity. -/
theorem unitChannel_exists [Simple (𝟙_ C)] [Simple X]
    (ss : IsFiniteSemisimple (D ⊗ X))
    (i : W.dual.functor.obj (.op D) ≅ X) :
    ∃ (s : 𝟙_ C ⟶ D ⊗ X) (p : D ⊗ X ⟶ 𝟙_ C), s ≫ p = 𝟙 _ ∧ p ≠ 0 := by
  let s : 𝟙_ C ⟶ D ⊗ X := (W.represents D).homEquiv i.hom
  have hs : s ≠ 0 := by
    intro h
    have hz : (W.represents D).homEquiv (0 : W.dual.functor.obj (.op D) ⟶ X) =
        (0 : 𝟙_ C ⟶ D ⊗ X) := by
      rw [Functor.CorepresentableBy.homEquiv_eq]
      simp [weakDualFunctor]
    have hi : i.hom = 0 := (W.represents D).homEquiv.injective (h.trans hz.symm)
    exact id_nonzero X (by rw [← i.inv_hom_id, hi, Limits.comp_zero])
  obtain ⟨p,hp⟩ := ss.simple_map_retract hs
  exact ⟨s,p,hp,fun h => id_nonzero (𝟙_ C) (by rw [← hp, h, Limits.comp_zero])⟩

/-- The nonvanishing criterion for rigidity in a semisimple category.
Choose any nonzero projection of the dual pair onto its unit summand.
No braiding, linearity over a field, or choice of a pivotal structure is required. -/
theorem rigid_iff_unitChannel (semisimple : ∀ Y : C, IsFiniteSemisimple Y)
    (p : ∀ Y : C, Simple Y → (W.dual.functor.obj (.op Y) ⊗ Y ⟶ 𝟙_ C))
    (hp : ∀ Y h, p Y h ≠ 0) :
    Nonempty (RigidCategory C) ↔ ∀ Y h, W.projectedCup Y (p Y h) ≠ 0 := by
  constructor
  · rintro ⟨r⟩ Y h
    exact W.projectedCup_ne_zero Y _ (hp Y h)
  intro h
  have dual (Y : C) : Nonempty (HasRightDual Y) := by
    obtain ⟨n, V, hV, ⟨i⟩⟩ := semisimple Y
    let (j : Fin n) : Simple (V j) := hV j
    have ev (j : Fin n) := W.contraction_of_projectedCup (V j) _ (h _ (hV j))
    let (j : Fin n) : HasRightDual (V j) :=
      { rightDual := _, exact := W.exactPairingOfContractsCup _ _ (ev j).choose_spec }
    exact ⟨hasRightDualOfBiproduct V i⟩
  let : RightRigidCategory C := { rightDual := fun Y => (dual Y).some }
  exact ⟨{ rightDual := fun Y => (dual Y).some, leftDual := W.leftDualOfRightRigid }⟩

/-- BK 5.3.13 in a form independent of the choice of unit projections.
The nonzero endomorphism here is the coefficient of the unit summand
after projection of the first pair of factors. -/
theorem rigid_iff_all_unitChannels [Simple (𝟙_ C)]
    (ss : ∀ Y : C, IsFiniteSemisimple Y)
    (dd : ∀ Y : C, Nonempty (W.dual.functor.obj (.op (W.dual.functor.obj (.op Y))) ≅ Y)) :
    Nonempty (RigidCategory C) ↔
      ∀ Y : C, Simple Y → ∀ p : W.dual.functor.obj (.op Y) ⊗ Y ⟶ 𝟙_ C,
        p ≠ 0 → W.projectedCup Y p ≠ 0 := by
  constructor
  · rintro ⟨r⟩ Y _ p hp
    exact W.projectedCup_ne_zero Y p hp
  intro h
  have ex (Y : C) (hy : Simple Y) :
      ∃ p : W.dual.functor.obj (.op Y) ⊗ Y ⟶ 𝟙_ C, p ≠ 0 := by
    obtain ⟨s,p,_,hp⟩ := W.unitChannel_exists Y (ss _) (dd Y).some
    exact ⟨p,hp⟩
  exact (W.rigid_iff_unitChannel ss (fun Y hy => (ex Y hy).choose)
    fun Y hy => (ex Y hy).choose_spec).mpr fun Y hy => h Y hy _ (ex Y hy).choose_spec

end CatLib.WeakRigidity
