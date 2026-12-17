/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FourMinimum

/-! # Theorem 8.3 and the two small orbits

Precomposition with an odd functor exchanges the two profiles.
A single set of coordinates on the principal shading suffices
because restriction by the endpoint involution detects equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Actions HeckeRules SemisimpleModuleModel MixedFour
open scoped goldenRatio Classical
attribute [local instance] mixedFusion mixedAbelian mixedLinear mixedFinite
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {M N P : SemisimpleModuleModel.{u} ℂ C}
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ
local instance shadingRigid : RigidCategory D := (mixedFusion M).rigid

/-- The algebra input concerns only the unique simple of dimension
`3 + 6φ` in the reverse dual at one rank-two module. -/
def X5Presentations (M : SemisimpleModuleModel.{u} ℂ C) : Prop :=
  ∀ e : Fin 7 ≃ SimpleClass (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ, Row.r2.Realizes e →
    AlgebraX5.Presentation (e 5).rep

include h in
theorem opposite (hm : H.Lifts M .r2) (hp : H.Lifts P .r2)
    (ne : moduleClass M ≠ moduleClass P) (hn : H.Lifts N .r4) :
    Minimum M N ↔ ¬ Minimum P N := by
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier N.carrier ℂ)
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C P.carrier N.carrier ℂ)
  obtain ⟨e,R,_⟩ := h.mixed_exceptional H hm
  obtain ⟨g,S,_⟩ := h.mixed_exceptional H hp
  obtain ⟨A,eval⟩ := scaled hm hn e
  obtain ⟨T,ev⟩ := scaled hp hn g
  obtain ⟨G,hg⟩ := h.mixed_minimum H hp hm ne.symm
  rw [minimum_iff R A (six h hm hn) eval, minimum_iff S T (six h hp hn) ev]
  exact Columns.opposite _ _ (related R A _ eval S T _ ev G.rep hg)

include h in
theorem minimum_unique (hm : H.Lifts M .r2) (cells : X5Presentations M)
    (hn : H.Lifts N .r4) (hp : H.Lifts P .r4) (n : Minimum M N) (p : Minimum M P) :
    moduleClass N = moduleClass P := by
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier N.carrier ℂ)
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier P.carrier ℂ)
  obtain ⟨e,R,_,du⟩ := h.mixed_exceptional H hm
  obtain ⟨A,eval⟩ := scaled hm hn e
  obtain ⟨T,ev⟩ := scaled hm hp e
  have eq : fusionDualClass ℂ (e 3) = e 4 := du 3
  let := simple_rightDual ℂ (e 3).rep
  let d : ((e 3).rep)ᘁ ≅ (e 4).rep :=
    (SimpleClass.repOfIso ((e 3).repᘁ)).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq)
  obtain ⟨E⟩ := typeI_unique R A (six h hm hn) d T (six h hm hp) (cells e R.dim)
    ((minimum_iff R A _ eval).mp n) ((minimum_iff R T _ ev).mp p)
  exact moduleClass_eq.mpr ⟨reflect_mixed M N P E⟩

variable (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (swap : H.Reverses F) (hm : H.Lifts M .r2)
    (ne : moduleClass M ≠ moduleClass (M.restrict F))

include h swap hm ne

theorem exchange_minimum (hn : H.Lifts N .r4) :
    Minimum M (N.restrict F) ↔ ¬ Minimum M N := by
  rw [h.opposite H hm (H.lifts_restrict F swap hm) ne
    (show H.Lifts (N.restrict F) .r4 from H.lifts_restrict F swap hn),
    minimum_restrict_iff]

theorem exchange_four_ne (hn : H.Lifts N .r4) : moduleClass N ≠ moduleClass (N.restrict F) := by
  intro eq
  have a := h.exchange_minimum H F swap hm ne hn
  have b : Minimum M N ↔ Minimum M (N.restrict F) :=
    ⟨fun n => n.transport eq,fun n => n.transport eq.symm⟩
  tauto

theorem same_shading (cells : X5Presentations M) (hn : H.Lifts N .r4) (hp : H.Lifts P .r4)
    (eq : Minimum M N ↔ Minimum M P) : moduleClass N = moduleClass P := by
  by_cases n : Minimum M N
  · exact h.minimum_unique H hm cells hn hp n (eq.mp n)
  apply (restrictPerm ℂ F).injective
  exact h.minimum_unique H hm cells
    (show H.Lifts (N.restrict F) .r4 from H.lifts_restrict F swap hn)
    (show H.Lifts (P.restrict F) .r4 from H.lifts_restrict F swap hp)
    ((h.exchange_minimum H F swap hm ne hn).mpr n)
    ((h.exchange_minimum H F swap hm ne hp).mpr (mt eq.mpr n))

theorem four_orbit (cells : X5Presentations M) (hn : H.Lifts N .r4) (hp : H.Lifts P .r4) :
    moduleClass P = moduleClass N ∨ moduleClass P = moduleClass (N.restrict F) := by
  by_cases eq : Minimum M P ↔ Minimum M N
  · exact .inl (h.same_shading H F swap hm ne cells hp hn eq)
  right
  refine h.same_shading H F swap hm ne cells hp
    (show H.Lifts (N.restrict F) .r4 from H.lifts_restrict F swap hn) ?_
  rw [h.exchange_minimum H F swap hm ne hn]
  tauto

theorem count_two : Nat.card (H.Fiber .r2) = 2 := by
  let : Finite (ModuleClass C) := finite_classes ℂ C
  let x : H.Fiber .r2 := ⟨moduleClass M, (H.actionRow_iff M _).mpr hm⟩
  let y : H.Fiber .r2 := ⟨moduleClass (M.restrict F),
    (H.actionRow_iff (M.restrict F) _).mpr (H.lifts_restrict F swap hm)⟩
  have inj : Function.Injective (fun b : Bool => if b then x else y) := by
    have e : x ≠ y := fun eq => ne (congrArg Subtype.val eq)
    intro b c
    cases b <;> cases c <;> simp [e, Ne.symm e]
  exact le_antisymm (h.two_bound H) (by simpa using Nat.card_le_card_of_injective _ inj)

theorem two_orbit (x : ModuleClass C) (hx : H.actionRow x = .r2) :
    x = moduleClass M ∨ x = moduleClass (M.restrict F) := by
  let a : H.Fiber .r2 := ⟨moduleClass M, (H.actionRow_iff M _).mpr hm⟩
  let b : H.Fiber .r2 := ⟨moduleClass (M.restrict F),
    (H.actionRow_iff (M.restrict F) _).mpr (H.lifts_restrict F swap hm)⟩
  let c : H.Fiber .r2 := ⟨x,hx⟩
  by_cases q : x = moduleClass M
  · exact .inl q
  have un := (Nat.card_eq_two_iff' a).mp (h.count_two H F swap hm ne)
  exact .inr (congrArg Subtype.val (un.unique
    (show c ≠ a from fun e => q (congrArg Subtype.val e))
    (show b ≠ a from fun e => ne (congrArg Subtype.val e.symm))))

theorem count_four_of_lift (cells : X5Presentations M) (hn : H.Lifts N .r4) :
    Nat.card (H.Fiber .r4) = 2 := by
  let x : H.Fiber .r4 := ⟨moduleClass N, (H.actionRow_iff N _).mpr hn⟩
  let y : H.Fiber .r4 := ⟨moduleClass (N.restrict F),
    (H.actionRow_iff (N.restrict F) _).mpr (H.lifts_restrict F swap hn)⟩
  refine Nat.card_eq_two_iff.mpr ⟨x,y,fun eq =>
    h.exchange_four_ne H F swap hm ne hn (congrArg Subtype.val eq), ?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨p,hp⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  change p = moduleClass N ∨ p = moduleClass (N.restrict F)
  induction p using Quotient.inductionOn with
  | _ P => exact h.four_orbit H F swap hm ne cells hn ((H.actionRow_iff P _).mp hp)

end CatLib.MoritaClassification.HeckeCenter
