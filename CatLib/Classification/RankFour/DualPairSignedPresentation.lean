/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:58:34 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairSignedRing
public import CatLib.Classification.RankFour.DualPairCharacters
public import CatLib.Classification.RankFour.NormalForm

/-! # The signed dual-pair presentation is the actual quotient of the cover

The positive lifts preserve the unit and commute with duals. Consequently
twice their multiplicity minus the ambient multiplicity has the same
unit, pairing and cyclic symmetries. Positivity of the dimension at the
self-dual nonunit equates the two possible oriented coefficients.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open scoped Classical
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private structure Rules (t : Fin 4 → Fin 4 → Fin 4 → ℤ) : Prop where
  leftUnit : ∀ j k, t 0 j k = if j=k then 1 else 0
  rightUnit : ∀ i k, t i 0 k = if i=k then 1 else 0
  pairing : ∀ i j, t i j 0 = if pairDual i = j then 1 else 0
  anti : ∀ i j k, t i j k = t (pairDual j) (pairDual i) (pairDual k)
  cycle : ∀ i j k, t i j k = t j (pairDual k) (pairDual i)

private theorem rules_of_embedding (x : Fin 4 → SimpleClass C) (inj : Function.Injective x)
    (u : x 0 = fusionUnitClass ℂ) (d : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    Rules (fun i j k => (fusionMultiplicity ℂ (x i).rep (x j).rep (x k).rep : ℤ)) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  let v (i) := e.symm (x i)
  let t := categoryTable ℂ e
  let D (i) := e.symm (fusionDualClass ℂ (e i))
  have laws := categoryTable_laws ℂ e
  have du (i) : D (v i) = v (pairDual i) := by simp [D,v,d]
  have vi : Function.Injective v := e.symm.injective.comp inj
  have duu (i) : pairDual (pairDual i) = i := by fin_cases i <;> rfl
  have unit : e.symm (fusionUnitClass ℂ) = v 0 := congrArg _ u.symm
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
open scoped CatLib.RankFour.DualPairCover.Cover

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
    @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
  exact (fusionDualClass ℂ (positiveClass C i)).of_rep.symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨r ≪≫ z.symm⟩).trans (positiveClass C (fusionDualClass ℂ i)).of_rep)

private theorem signed_rules (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (d : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    Rules (fun i j l => signedCoefficient C (x i) (x j) (x l)) := by
  let := Fintype.ofEquiv _ (simpleClasses C)
  let f (i : Fin 4) := positiveClass C (x i)
  have inj : Function.Injective f := fun i j eq => x.injective (congrArg Prod.snd ((simpleClasses C).injective eq))
  have hc := rules_of_embedding f inj ((congrArg (positiveClass C) u).trans (positiveClass_unit C))
    (fun i => (positiveClass_dual C _).trans (congrArg (positiveClass C) (d i)))
  have hb := rules_of_embedding x x.injective u d
  let V (i j l : Fin 4) : ℤ := fusionMultiplicity ℂ (f i).rep (f j).rep (f l).rep
  let U (i j l : Fin 4) : ℤ := fusionMultiplicity ℂ (x i).rep (x j).rep (x l).rep
  change Rules V at hc
  change Rules U at hb
  have eq (i j l : Fin 4) : signedCoefficient C (x i) (x j) (x l) = 2*V i j l - U i j l := by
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

private def provisional (a b c d e f q : ℤ) : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![1,a,b,b], ![0,b,c,d], ![0,b,d,q]],
    ![![0,0,1,0], ![0,b,q,d], ![0,d,e,f], ![1,c,e,e]],
    ![![0,0,0,1], ![0,b,d,c], ![1,q,e,e], ![0,d,f,e]]]

/-- The signed table of the normalized cover has the same six-parameter
presentation as the unsigned table, and satisfies the four signed equations. -/
theorem signed_normal_form (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    ∃ a b c d e f : ℤ, (fun i j l => signedCoefficient C (x i) (x j) (x l)) =
      dualPairTable a b c d e f ∧ DualPairEquations a b c d e f := by
  let t (i j l : Fin 4) := signedCoefficient C (x i) (x j) (x l)
  have rules : Rules t := signed_rules C x u dual
  obtain ⟨unitL,unitR,pairing,anti,cycle⟩ := rules
  have twice (i j k) : t i j k = t (pairDual k) i (pairDual j) := by
    have di (i) : pairDual (pairDual i) = i := by fin_cases i <;> rfl
    simpa only [di] using (cycle i j k).trans (cycle _ _ _)
  let a := t 1 1 1
  let b := t 1 1 2
  let c := t 1 2 2
  let d := t 1 2 3
  let e := t 2 2 2
  let f := t 2 2 3
  let q := t 1 3 3
  have shape : t = provisional a b c d e f q := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [provisional, Matrix.cons_val, unitL, unitR, pairing, pairDual,
        a, b, c, d, e, f, q] <;>
      first | exact cycle _ _ _ | exact twice _ _ _ | exact anti _ _ _
            | exact (cycle _ _ _).trans (anti _ _ _) | exact (twice _ _ _).trans (anti _ _ _)

  let v (i : Fin 4) := quantumDimension ℂ (comparison.hom.app (x i).rep)
  have ch (i j) : v i * v j = ∑ k, (t i j k : ℂ)*v k := by
    have eq := dimension_product C (x i) (x j)
    rw [← x.sum_comp] at eq
    simpa [t,v,signedCoefficient,lift] using eq
  have cq : c = q := by
    have m := (ch 2 3).symm.trans ((mul_comm _ _).trans (ch 3 2))
    rw [shape] at m
    norm_num [provisional,Fin.sum_univ_four,Matrix.cons_val] at m
    have nz : v 1 ≠ 0 := simple_quantumDimension_ne_zero (X := (x 1).rep) ℂ (comparison.app (x 1).rep)
    exact m.resolve_right nz
  have val : t = dualPairTable a b c d e f := by
    rw [shape,←cq]
    rfl
  refine ⟨a,b,c,d,e,f,val,(dualPair_associative_iff ..).mp ?_⟩
  rw [← val]
  intro i j k l
  have h := signedCoefficient_assoc C (x i) (x j) (x k) (x l)
  rw [← x.sum_comp, ← x.sum_comp] at h
  exact h

end CatLib.RankFour.DualPairCover
