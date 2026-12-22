/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:08:34 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Complement

/-! # The s-simple factors of a completely anisotropic category

Theorem 4.13 of Davydov–Nikshych–Ostrik, at the level of classes.
All factors are indexed by subcategories in the original ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

local instance finiteLattice : Finite (Sub) :=
  Finite.of_injective (fun S => (S : Set (SimpleClass X.C))) SetLike.coe_injective

def factors (S : Sub) : Finset (Sub) :=
  ({T | SSimple T ∧ T ≤ S} : Set (Sub)).toFinset

@[simp] theorem mem_factors : T ∈ factors X S ↔ SSimple T ∧ T ≤ S := by
  simp [factors]

omit [Fintype (SimpleClass X.C)] in
theorem SSimple.ne_center (h : SSimple S) : S ≠ E :=
  fun e => h.nonpointed (e.le.trans (center_le_pointed X))

theorem SSimple.orthogonal (h : SSimple S) (t : SSimple T) (ne : S ≠ T) :
    S ≤ T.centralizer := by
  apply t.centralizes X.base
  rcases h.simple (S ⊓ T) (le_inf h.center t.center) inf_le_left with e|e
  · exact e.le
  rcases t.simple S h.center (e.ge.trans inf_le_right) with f|f
  · exact False.elim (h.ne_center X f)
  exact False.elim (ne f)

theorem SSimple.le_pointed_centralizer (h : SSimple S) : S ≤ (P).centralizer := by
  apply (le_centralizer_iff ..).mpr
  apply h.centralizes X.base
  rcases h.simple (P ⊓ S) (le_inf (center_le_pointed X) h.center) inf_le_right with e|e
  · exact e.le
  exact False.elim (h.nonpointed (e.ge.trans inf_le_left))

variable (an : IsCompletelyAnisotropic ℂ X.C)

include an in
theorem SSimple.not_self (h : SSimple S) : ¬ S ≤ S.centralizer := by
  intro le
  exact h.ne_center X ((inf_eq_left.mpr le).symm.trans (meet X h.center an))

include an in
theorem factors_complement (t : SSimple T) :
    factors X (S ⊓ T.centralizer) = (factors X S).erase T := by
  ext U
  rw [mem_factors,le_inf_iff,Finset.mem_erase,mem_factors]
  exact ⟨fun ⟨h,l,o⟩ => ⟨fun e => t.not_self X an (e ▸ o),h,l⟩,
    fun ⟨n,h,l⟩ => ⟨h,l,h.orthogonal X t n⟩⟩

include an in
theorem exists_factor (h : E < S) (l : S ≤ (P).centralizer) :
    ∃ T, T ∈ factors X S := by
  let A := Finset.univ.filter (fun T : Sub => E < T ∧ T ≤ S)
  obtain ⟨T,t,m⟩ := Finset.exists_min_image A fpDim
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,le_rfl⟩⟩
  obtain ⟨e,b⟩ := (Finset.mem_filter.mp t).2
  refine ⟨T,(mem_factors X).mpr ⟨⟨e.le,?_,?_⟩,b⟩⟩
  · intro p
    exact e.not_ge ((le_inf p (b.trans l)).trans_eq (meet X (center_le_pointed X) an))
  intro U o r
  rcases o.eq_or_lt with eq|gt
  · exact .inl eq.symm
  exact .inr (r.eq_of_not_lt fun lt =>
    (strictMono_fpDim lt).not_ge (m U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt,r.trans b⟩)))

theorem sum_factors (h : E ≤ S) (l : S ≤ (P).centralizer) :
    ∑ T ∈ factors X S, pieceClass X an T = pieceClass X an S := by
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    rcases h.eq_or_lt with rfl|lt
    · have z : factors X (E) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro T t
        obtain ⟨a,b⟩ := (mem_factors X).mp t
        exact a.ne_center X (le_antisymm b a.center)
      rw [z,Finset.sum_empty,pieceClass_center]
    obtain ⟨T,t⟩ := exists_factor X an lt l
    obtain ⟨a,b⟩ := (mem_factors X).mp t
    have p : S ⊓ T.centralizer < S :=
      lt_of_le_of_ne inf_le_left fun e => a.not_self X an (b.trans (e.ge.trans inf_le_right))
    rw [← Finset.add_sum_erase _ _ t,← factors_complement X an a,
      ih _ p (center_complement X h T) (inf_le_left.trans l),pieceClass_add X an a.center b]

theorem decomposition :
    classOf X = pieceClass X an (P) + ∑ T ∈ factors X ⊤, pieceClass X an T := by
  have eq : factors X ⊤ = factors X (P).centralizer := by
    ext T
    rw [mem_factors,mem_factors]
    exact ⟨fun h => ⟨h.1,h.1.le_pointed_centralizer X⟩,fun h => ⟨h.1,le_top⟩⟩
  have e := pieceClass_add X an (center_le_pointed X) le_top
  rw [top_inf_eq,pieceClass_top] at e
  rw [eq,sum_factors X an (centralizer_antitone le_top) le_rfl,e]

end CatLib.SuperWitt
