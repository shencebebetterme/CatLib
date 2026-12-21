/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:11:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Bijection

/-! # Changing the value functor of a universal integral -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory


variable {C : Type*} [Category* C] {F J K : C ⥤ C}
variable {P : ∀ {I : C ⥤ C}, (F ⟶ I) → Prop}

namespace Universal

variable {v : F ⟶ J} (h : Universal P v)
include h

theorem unique {g : J ⟶ J} (e : v ≫ g = v) : g = 𝟙 J :=
  (h.2 v h.1).unique e (comp_id v)

def compare {w : F ⟶ K} (t : Universal P w) : J ≅ K := by
  let f := (h.2 w t.1).exists.choose
  let g := (t.2 v h.1).exists.choose
  have e : v ≫ f = w := (h.2 w t.1).exists.choose_spec
  have u : w ≫ g = v := (t.2 v h.1).exists.choose_spec
  exact ⟨f,g,h.unique (by rw [← assoc,e,u]),t.unique (by rw [← assoc,u,e])⟩

theorem change (i : J ≅ K) (t : P (v ≫ i.hom)) : Universal P (v ≫ i.hom) := by
  refine ⟨t,?_⟩
  intro I c hc
  obtain ⟨g,e,q⟩ := h.2 c hc
  refine ⟨i.inv ≫ g,by dsimp only; rw [assoc,Iso.hom_inv_id_assoc,e],fun f eq => ?_⟩
  have u := q (i.hom ≫ f) (by dsimp only; rw [← assoc,eq])
  rw [← u,Iso.inv_hom_id_assoc]

/-- Splitting by an endomorphism of the input identity functor suffices,
because naturality makes this splitting commute with the comparison. -/
theorem split {w : F ⟶ J} (t : P w) (s : 𝟭 C ⟶ 𝟭 C)
    (e : w ≫ Functor.whiskerRight s J = v) : Universal P w := by
  obtain ⟨g,u,_⟩ := h.2 w t
  let a := Functor.whiskerRight s J
  have f : g ≫ a = 𝟙 J := h.unique (by rw [← assoc,u]; exact e)
  have b : a ≫ g = 𝟙 J := by
    rw [← f]
    exact NatTrans.ext (funext fun X => g.naturality (s.app X))
  let i : J ≅ J := ⟨g,a,f,b⟩
  have p : v ≫ i.hom = w := u
  exact p ▸ h.change i (p.symm ▸ t)

end Universal

end CatLib.Bimonad.Integral
