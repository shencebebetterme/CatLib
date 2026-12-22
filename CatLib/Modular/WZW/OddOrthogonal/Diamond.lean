/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:16:40 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Phases

/-! # Mixing the two possible orders of adding a pair of boxes -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}

namespace Graph
variable (g : Graph n x)

theorem via (h : Lift n m (g.shape m j).val b) (v : Lift n (m+1) (g.shape (m+1) i).val a)
    (e : Edge x.rep j i) : ∃ u, Across n b a u := by
  obtain ⟨u,p⟩ := (g.edge m j i).mp e
  exact ⟨u,h.across v (by omega) p⟩

theorem diamond (v : Lift n (m+2) (g.shape (m+2) i).val a)
    (h : Lift n (m+1) (g.shape (m+1) j).val b)
    (q : Lift n (m+1) (g.shape (m+1) k).val c) (l : Lift n m (g.shape m z).val (b ⊓ c))
    {y f} (u : AddBox b a y) (w : AddBox c a f) (ne : y ≠ f)
    (t : L) (e : Edge x.rep z t) (p : Edge x.rep t i) : t = j ∨ t = k := by
  obtain ⟨d,dv⟩ := (g.shape (m+1) t).property.lift (m+1)
  obtain ⟨_,r⟩ := g.via l dv e
  obtain ⟨_,s⟩ := g.via dv v p
  have := u.card
  have := (u.meet w ne).card
  rcases r with ⟨x,r,_⟩|⟨x,r,_⟩ <;> rcases s with ⟨y,s,_⟩|⟨y,s,_⟩ <;>
    try (have := r.card; have := s.card; omega)
  rcases u.diamond w r s with rfl|rfl
  · exact .inl ((g.shape _).injective (Subtype.ext (dv.label h)))
  exact .inr ((g.shape _).injective (Subtype.ext (dv.label q)))

theorem new_box (v : Lift n (m+2) (g.shape (m+2) i).val a)
    (h : Lift n (m+1) (g.shape (m+1) j).val b) (e : Edge x.rep j i)
    (new : ¬ Occurs (tower x.rep m) i) (old : Occurs (tower x.rep (m+1)) j)
    (period : g.shape (m+2) = g.shape m) : ∃ y, AddBox b a y := by
  have rem : Lift n m (g.shape m i).val a := by
    rw [← period]
    exact ⟨v.base,v.side,by have := v.parity; omega⟩
  have := (g.occurs h).mp old
  have := mt (g.occurs rem).mpr new
  obtain ⟨_,r⟩ := g.via h v e
  rcases r with ⟨y,r,_⟩|⟨y,r,_⟩
  · exact ⟨y,r⟩
  have := r.card
  omega

end Graph

namespace Phases

theorem connected (p : Phases g r w s) (period : ∀ m, g.shape (m+2) = g.shape m) :
    Connected r x := by
  intro m i j k new hj hk ej ek ne
  obtain ⟨a,v⟩ := (g.shape (m+2) i).property.lift (m+2)
  obtain ⟨b,h⟩ := (g.shape (m+1) j).property.lift (m+1)
  obtain ⟨c,q⟩ := (g.shape (m+1) k).property.lift (m+1)
  have diff : (g.shape (m+1) j).val ≠ (g.shape (m+1) k).val :=
    fun e => ne ((g.shape _).injective (Subtype.ext e))
  obtain ⟨y,u⟩ := g.new_box v h ej new hj (period m)
  obtain ⟨f,t⟩ := g.new_box v q ek new hk (period m)
  have sep : y ≠ f := by
    rintro rfl
    obtain rfl := u.source t
    exact diff (h.label q)
  have hy := u.meet t sep
  have hf : AddBox (b ⊓ c) c y := by rw [inf_comm]; exact t.meet u sep.symm
  have ha := v.fits_of_pair g.rank h.base q.base
    (h.move v (u:=content n y) (.inl ⟨_,u,rfl⟩))
    (q.move v (u:=content n f) (.inl ⟨_,t,rfl⟩)) diff
  have hb := (g.occurs h).mp hj
  have hp := h.parity
  have size := hy.card
  obtain ⟨d,hd⟩ := (ha.mono (hy.le.trans u.le)).fold m (by omega)
  let z := (g.shape m).symm ⟨d,hd.base⟩
  have l : Lift n m (g.shape m z).val (b ⊓ c) := by simpa [z] using hd
  have old := (g.occurs l).mpr (by omega)
  have neq : i ≠ z := fun e => new (e.symm ▸ old)
  have b₁ := l.move h (u:=content n f) (.inl ⟨_,hy,rfl⟩)
  have b₂ := l.move q (u:=content n y) (.inl ⟨_,hf,rfl⟩)
  exact ⟨z,old,(g.edge m _ _).mpr ⟨_,b₁⟩,(g.edge m _ _).mpr ⟨_,b₂⟩,
    g.diamond v h q l u t sep,.inl (p.excludes u t ha sep neq b₁
      (h.move v (.inl ⟨_,u,rfl⟩)))⟩

theorem spans [ExactPairing x.rep x.rep] (p : Phases g r w s)
    (period : ∀ m, g.shape (m+2) = g.shape m) {P : Parameters} (S : Skein P x.rep) :
    S.Spans := by
  intro R cl up cross proj
  refine full_local (r:=r) (fun m j _ => p.separate (m+1) j)
    (fun _ j _ => g.mult j) (p.connected period) R cl up cross ?_
  intro m
  have e := g.mult x (o)
  have v : fusionMultiplicity ℂ x.rep x.rep (o).rep = 1 :=
    le_antisymm e (occurs_iff.mp g.returns)
  have b : Module.finrank ℂ (𝟙_ C ⟶ x.rep ⊗ x.rep) = 1 := by
    exact (LinearEquiv.finrank_eq
      (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ (C:=C)) (Iso.refl (x.rep ⊗ x.rep)))).symm.trans v
  obtain ⟨z,hz⟩ := S.contract_eq b (tower x.rep m)
  rw [hz]
  exact (cl _).smul z (proj m)

end Phases
end CatLib.WZW.OrthogonalDiagram
