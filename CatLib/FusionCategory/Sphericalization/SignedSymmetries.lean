/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:37:55 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedSignedRing

/-! # The unit and cyclic symmetries of the normalized signed table

Generalized from the dual-pair calculation by Ce Shen in
`Classification/RankFour/DualPairSignedPresentation`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

variable {n : ℕ}

/-- The linear equations shared by ordinary and signed structure constants. -/
structure Symmetries (o : Fin n) (pairDual : Fin n → Fin n) (t : Fin n → Fin n → Fin n → ℤ) : Prop where
  leftUnit : ∀ j k, t o j k = if j=k then 1 else 0
  rightUnit : ∀ i k, t i o k = if i=k then 1 else 0
  pairing : ∀ i j, t i j o = if pairDual i = j then 1 else 0
  anti : ∀ i j k, t i j k = t (pairDual j) (pairDual i) (pairDual k)
  cycle : ∀ i j k, t i j k = t j (pairDual k) (pairDual i)

variable {o : Fin n} {pairDual : Fin n → Fin n}

private theorem rules_of_embedding (x : Fin n → SimpleClass C) (inj : Function.Injective x)
    (u : x o = fusionUnitClass ℂ) (d : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    Symmetries o pairDual (fun i j k => (fusionMultiplicity ℂ (x i).rep (x j).rep (x k).rep : ℤ)) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  let v (i) := e.symm (x i)
  let t := categoryTable ℂ e
  let D (i) := e.symm (fusionDualClass ℂ (e i))
  have laws := categoryTable_laws ℂ e
  have du (i) : D (v i) = v (pairDual i) := by simp [D,v,d]
  have vi : Function.Injective v := e.symm.injective.comp inj
  have duu (i) : pairDual (pairDual i) = i := by
    apply vi
    rw [← du,← du]
    exact laws.dual_involutive _
  have unit : e.symm (fusionUnitClass ℂ) = v o := congrArg _ u.symm
  have val (i j k) : t (v i) (v j) (v k) = fusionMultiplicity ℂ (x i).rep (x j).rep (x k).rep := by simp [t,v,categoryTable]
  obtain ⟨L,R,_,P,A,_⟩ := laws
  constructor
  · intro j k
    have eq := L (v j) (v k)
    change t _ (v j) (v k) = _ at eq
    rw [unit,val] at eq
    simpa [vi.eq_iff] using congrArg ((↑) : ℕ → ℤ) eq
  · intro i k
    have eq := R (v i) (v k)
    change t (v i) _ (v k) = _ at eq
    rw [unit,val] at eq
    simpa [vi.eq_iff] using congrArg ((↑) : ℕ → ℤ) eq
  · intro i j
    have eq := P (v i) (v j)
    change t (v i) (v j) _ = if D (v i) = v j then 1 else 0 at eq
    rw [unit,val,du] at eq
    simpa [vi.eq_iff] using congrArg ((↑) : ℕ → ℤ) eq
  · intro i j k
    have eq := A (v i) (v j) (v k)
    change t (v i) (v j) (v k) = t (D (v j)) (D (v i)) (D (v k)) at eq
    simpa only [du,val] using congrArg ((↑) : ℕ → ℤ) eq
  · intro i j k
    have eq := (categoryTable_laws ℂ e).coeff_cyclic (v i) (v j) (v (pairDual k))
    change t (v i) (v j) (D (v (pairDual k))) = t (v j) (v (pairDual k)) (D (v i)) at eq
    simpa only [du,duu,val] using congrArg ((↑) : ℕ → ℤ) eq

variable (C)
open scoped CatLib.BalancedCover.Cover

abbrev positiveClass (i : SimpleClass C) := simpleClasses C (false,i)

private theorem positiveClass_unit : positiveClass C (fusionUnitClass ℂ) = fusionUnitClass ℂ := by
  let U := fusionUnitClass (C := C) ℂ
  let u : positive C U ≅ 𝟙_ (Cover C) :=
    SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison (C := C)).hom.naturality _)
  have e := positiveRepIso C U ≪≫ u ≪≫ (fusionUnitClassRepIso (C := Cover C) ℂ).symm
  exact (positiveClass C U).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨e⟩).trans (fusionUnitClass (C := Cover C) ℂ).of_rep)

private theorem positiveClass_dual (i : SimpleClass C) :
    fusionDualClass ℂ (positiveClass C i) = positiveClass C (fusionDualClass ℂ i) := by
  let := simple_rightDual ℂ i.rep
  let := simple_rightDual ℂ (positiveClass C i).rep
  let e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  let f := (SphericalCover.uniformFunctor (comparison (C := C)) false).mapIso e
  let z := SphericalCover.signedRepIso (comparison (C := C)) false (fusionDualClass ℂ i) ≪≫ f ≪≫
    uniformDual C false i.rep ≪≫ dualIso (SphericalCover.signedRepIso (comparison (C := C)) false i)
  let r : (fusionDualClass ℂ (positiveClass C i)).rep ≅ ((positiveClass C i).repᘁ : Cover C) :=
    fusionDualClassRepIso ℂ _
  exact (fusionDualClass ℂ (positiveClass C i)).of_rep.symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨r ≪≫ z.symm⟩).trans (positiveClass C (fusionDualClass ℂ i)).of_rep)

/-- Keeping the lifts of positive dimension respects the unit and duals,
so the difference of positive and negative multiplicities has all five symmetries. -/
theorem signed_symmetries (x : Fin n ≃ SimpleClass C) (u : x o = fusionUnitClass ℂ)
    (d : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    Symmetries o pairDual (fun i j l => signedCoefficient C (x i) (x j) (x l)) := by
  let := Fintype.ofEquiv _ (simpleClasses C)
  let f (i : Fin n) := positiveClass C (x i)
  have inj : Function.Injective f := fun i j eq => x.injective (congrArg Prod.snd ((simpleClasses C).injective eq))
  have hc := rules_of_embedding f inj ((congrArg (positiveClass C) u).trans (positiveClass_unit C))
    (fun i => (positiveClass_dual C _).trans (congrArg (positiveClass C) (d i)))
  have hb := rules_of_embedding x x.injective u d
  let V (i j l : Fin n) : ℤ := fusionMultiplicity ℂ (f i).rep (f j).rep (f l).rep
  let U (i j l : Fin n) : ℤ := fusionMultiplicity ℂ (x i).rep (x j).rep (x l).rep
  change Symmetries o pairDual V at hc
  change Symmetries o pairDual U at hb
  have eq (i j l : Fin n) : signedCoefficient C (x i) (x j) (x l) = 2*V i j l - U i j l := by
    have hi := (fusionMultiplicity_congr ℂ (positiveRepIso C (x i)) (positiveRepIso C (x j)) (positiveRepIso C (x l))).trans (fusionMultiplicity_signs C _ _ _).1
    have h := signMultiplicity_add C (x i) (x j) (x l)
    dsimp only [signedCoefficient,V,U,f,positiveClass]
    omega
  constructor
  · intro i j; rw [eq,hc.leftUnit,hb.leftUnit]; ring
  · intro i j; rw [eq,hc.rightUnit,hb.rightUnit]; ring
  · intro i j; rw [eq,hc.pairing,hb.pairing]; ring
  · intro i j l; rw [eq,eq,hc.anti i j l,hb.anti i j l]
  · intro i j l; rw [eq,eq,hc.cycle i j l,hb.cycle i j l]

end CatLib.BalancedCover
