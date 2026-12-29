/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:27:06 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.ThreeWitt
public import CatLib.Classification.Modular.WittClasses
public import CatLib.Classification.RankFive.LevelFourFibers
public import CatLib.Models.SlTwo.LevelFour.Etale
public import CatLib.Models.WZW.ExceptionalThree.LevelFour

/-! # Oriented condensation at level four

Write q = exp(πi/6) and let z be the unmarked braiding parameter.
The four values q, q⁷, q⁵, q¹¹ reduce to two pointed categories of
rank three. The generator of the quotient has self-braiding z⁴. Thus the
first pair gives the standard line, the second its inverse, regardless
of the choice of ribbon sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "q₄" => qPhase 4 1

theorem standard_primitive : IsPrimitiveRoot (q₄) 12 := by
  rw [← standard_parameter]
  exact braided_classification.allowed _

/-- The first index records the orientation of the condensation. -/
def exponent (p : Fin 2 × Bool) : ℕ := 4*p.1.val + if p.2 then 7 else 1

/-- All four unmarked parameters, grouped by their condensed braiding. -/
def parameters : (Fin 2 × Bool) ≃ {z : ℂ // IsPrimitiveRoot z 12} := by
  let f (p : Fin 2 × Bool) : {z : ℂ // IsPrimitiveRoot z 12} :=
    ⟨(q₄) ^ exponent p, standard_primitive.pow_of_coprime _
      ((show ∀ p, (exponent p).Coprime 12 by decide) p)⟩
  have cover : ∀ j : Fin 12, j.val.Coprime 12 → ∃ p, exponent p = j.val := by decide
  refine Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨?_,?_⟩)
  · rintro ⟨z,hz⟩
    obtain ⟨j,hj,rfl⟩ := standard_primitive.eq_pow_of_pow_eq_one hz.pow_eq_one
    obtain ⟨p,hp⟩ := cover ⟨j,hj⟩ ((standard_primitive.pow_iff_coprime (by decide) j).mp hz)
    exact ⟨p,Subtype.ext (congrArg ((q₄) ^ ·) hp)⟩
  rw [Complex.natCard_isPrimitiveRoot,Nat.card_eq_fintype_card]
  decide

theorem parameters_apply (p : Fin 2 × Bool) :
    (parameters p).val = (q₄) ^ exponent p := rfl

def orientedClasses : Quotient braidedRel ≃ (Fin 2 × Bool) :=
  braided_classification.classesEquiv.trans parameters.symm

theorem coordinate_power (i : Fin 2) :
    Three.coordinate i = (q₄) ^ (4 * (i.val+1)) := by
  rw [Three.coordinate_eq,qPhase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem coordinate_injective : Function.Injective Three.coordinate := by
  intro i j e
  rw [coordinate_power,coordinate_power] at e
  have eq := standard_primitive.pow_inj (by omega) (by omega) e
  omega

theorem parameters_fourth (p : Fin 2 × Bool) :
    (parameters p).val ^ 4 = Three.coordinate p.1 := by
  rw [parameters_apply,← pow_mul,pow_eq_pow_mod _ standard_primitive.pow_eq_one,coordinate_power]
  exact congrArg ((q₄) ^ ·)
    ((show ∀ p, (exponent p*4)%12 = 4*(p.1.val+1) by decide) p)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = table 4)

/-- The oriented rank-three label of the unique proper condensation. -/
def reductionIndex : Fin 2 := (parameters.symm ⟨_,square_primitive e h⟩).1

theorem reductionIndex_fourth :
    (bracket e h ^ 2) ^ 4 = Three.coordinate (reductionIndex e h) := by
  have a := parameters_fourth (parameters.symm ⟨_,square_primitive e h⟩)
  rw [Equiv.apply_symm_apply] at a
  exact a

theorem reductionIndex_eq_iff (i : Fin 2) :
    reductionIndex e h = i ↔
      bracket e h ^ 2 = (q₄) ^ (4*i.val+1) ∨ bracket e h ^ 2 = (q₄) ^ (4*i.val+7) := by
  let z : {x : ℂ // IsPrimitiveRoot x 12} := ⟨_,square_primitive e h⟩
  change (parameters.symm z).1 = i ↔
    z.val = (parameters (i,false)).val ∨ z.val = (parameters (i,true)).val
  rw [← Subtype.ext_iff,← Subtype.ext_iff,← parameters.symm_apply_eq,← parameters.symm_apply_eq]
  generalize parameters.symm z = p
  rcases p with ⟨a,b⟩
  cases b <;> simp

private theorem standard_value : Witt.classOf (SU2.wittModel 4) = Three.value 0 :=
  SU2.Four.witt.trans (congrArg Subtype.val Label.cyclicThree_zero.symm)

variable {r : RibbonStructure C} (m : r.IsModular ℂ)

private theorem image_of_reference (X : Witt.Model ℂ) (f : Weight 4 ≃ SimpleClass X.C)
    (g : categoryTable ℂ f = table 4) (p : bracket f g ^ 2 = q₄) :
    ∃ σ : ℂ ≃+* ℂ, bracket e h ^ 2 = σ (q₄) ∧
      m.wittClass = Witt.classOf (X.conjugate σ) := by
  obtain ⟨σ,E,w⟩ := braided_model e h f g
  have rule := conjugate_rule f g σ
  have conj := bracket_conjugate f g σ
  let := FusionCategory.conjugate (C := X.C) σ
  refine ⟨σ,?_,m.nondegenerateModel.wittClass_eq (M := X.conjugate σ) E.symm⟩
  have a := map_bracket e h f rule E.equiv.functor (w 1).some
  rw [a,conj,← map_pow,p]

/-- The value of the original category in the Witt group, with no
restriction on either of the category universes. -/
theorem wittClass_eq : m.wittClass = Three.value (reductionIndex e h) := by
  obtain ⟨σ,parameter,eq⟩ := image_of_reference e h m (SU2.wittModel 4)
    (SU2.data 4).labels (SU2.data 4).categoryTable_eq standard_parameter
  rw [eq,← Witt.conjugate_classOf,standard_value]
  apply Three.conjugate_value
  rw [coordinate_power,map_pow,← parameter,← reductionIndex_fourth]
  rfl

theorem wittClass_iff (i : Fin 2) :
    m.wittClass = Three.value i ↔ (bracket e h ^ 2) ^ 4 = Three.coordinate i := by
  rw [wittClass_eq e h m, Three.value_injective.eq_iff,reductionIndex_fourth,
    coordinate_injective.eq_iff]

/-- The equivalence here is with the actual local module category of the
specified proper algebra. -/
theorem proper_local_iff {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) (i : Fin 2) :
    letI := ha.1.1
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (Three.label i).Model) ↔
      (bracket e h ^ 2) ^ 4 = Three.coordinate i := by
  let := ha.1.1
  let r := (ribbons e h).symm ⟨1,one_pow _⟩
  have mod := (prime e h r).1
  let X := mod.nondegenerateModel
  have max : IsMax (CondensableAlgebraClass.of ha) := by
    have nt : CondensableAlgebraClass.of ha ≠ ⊥ := fun z =>
      ne ((CondensableAlgebraClass.bot_eq_of_iff ha).mp z.symm)
    intro b le
    have nb : b ≠ ⊥ := fun z => nt (le_bot_iff.mp (le.trans z.le))
    exact ((unique_proper e h).unique nb nt).le
  have eq := (X.localModel ha).wittClass_eq_iff_braided (Three.label i).wittModel
    (X.localModel_anisotropic ha max) ((Three.label i).anisotropic Nat.prime_three)
  rw [X.wittClass_localModel,NondegenerateBraidedFusion.wittClass_model] at eq
  exact eq.symm.trans (wittClass_iff e h mod i)

theorem proper_local {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := ha.1.1
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules A)
      (Three.label (reductionIndex e h)).Model) :=
  (proper_local_iff e h ha ne _).mpr (reductionIndex_fourth e h)

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    (f : Weight 4 ≃ SimpleClass D) (g : categoryTable ℂ f = table 4)
    {s : RibbonStructure D} (n : s.IsModular ℂ)

theorem witt_eq_iff :
    m.wittClass = n.wittClass ↔ (bracket e h ^ 2) ^ 4 = (bracket f g ^ 2) ^ 4 := by
  rw [wittClass_eq f g n,wittClass_iff e h m,reductionIndex_fourth f g]

theorem witt_inverse_iff :
    m.wittClass = -n.wittClass ↔ (bracket e h ^ 2) ^ 4 ≠ (bracket f g ^ 2) ^ 4 := by
  rw [wittClass_eq e h m,wittClass_eq f g n,← Three.value_neg,Three.value_injective.eq_iff,
    reductionIndex_fourth,reductionIndex_fourth,Ne,coordinate_injective.eq_iff]
  exact (show ∀ i j : Fin 2, i = 1-j ↔ i ≠ j by decide) _ _

/-- The two-element fibers are fibers on actual unmarked braided classes. -/
def classWitt (x : Quotient braidedRel) := Three.value (orientedClasses x).1

theorem classWitt_mk (P : BraidedModel) (t : RibbonStructure P.C) :
    classWitt (Quotient.mk braidedRel P) =
      ((prime P.labels (rule P.toRealization) t).1).wittClass :=
  (wittClass_eq P.labels (rule P.toRealization) _).symm

def condensationFiber (i : Fin 2) : Bool ≃ {x // classWitt x = Three.value i} where
  toFun b := ⟨orientedClasses.symm (i,b),by rw [classWitt,Equiv.apply_symm_apply]⟩
  invFun x := (orientedClasses x.val).2
  left_inv b := by simp
  right_inv x := by
    apply Subtype.ext
    apply orientedClasses.injective
    change orientedClasses (orientedClasses.symm _) = _
    rw [Equiv.apply_symm_apply]
    have eq : (orientedClasses x.val).1 = i := Three.value_injective x.property
    exact Prod.ext eq.symm rfl

theorem card_condensation_fiber (i : Fin 2) :
    Nat.card {x // classWitt x = Three.value i} = 2 :=
  (Nat.card_congr (condensationFiber i).symm).trans (by rw [Nat.card_eq_fintype_card]; decide)

end CatLib.SlTwo.LevelFour
