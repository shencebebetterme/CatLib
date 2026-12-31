/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:15:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OffsetFrames
public import CatLib.FusionCategory.Frobenius.ArithmeticChamber

/-! # One potential solves the chamber equations at every five cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge Polygon Hodge.Weighted
variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r} {σ : Representation ℂ (Ordered r n) V} {b₀ : cocycles₁ (Rep.of σ)}

theorem Potential.interior {v : GroupOf r n → V} (p : Potential S f σ b₀ v)
    (h : Coherent (ordered r n) f) (q : Packets n) :
    ∃ u : Flag → V, ∀ e : Side,
      Joint S σ b₀ (q.loopAt r e.val.2.1) (q.loopAt r e.val.2.2)
        (u (Weighted.first e)) (u (last e)) := by
  have h₁ := q.ordered (show 0 < 1 by decide)
  have h₂ := q.ordered (show 1 < 2 by decide)
  have h₃ := q.ordered (show 2 < 3 by decide)
  have h₄ := q.ordered (show 3 < 4 by decide)
  have h₅ := q.bound
  obtain ⟨a,b,c,d,t,m,e₁,e₂,e₃,e₄,e₅⟩ := h.inside
    (e := n-q.cut 4) (a := n-q.cut 3) (b := n-q.cut 2) (c := n-q.cut 1) (d := n-q.cut 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  let u := atFlag (v a) (v b) (v c) (v d) (v t)
  have j (i : Fin 5) : Joint S σ b₀ (q.loopAt r (fiveSides i).val.2.1)
      (q.loopAt r (fiveSides i).val.2.2)
      (u (Weighted.first (fiveSides i))) (u (last (fiveSides i))) := by
    have v₀ := (p.joint m e₄).reverse
    have v₁ := (p.joint (m.next e₁) e₂).reverse
    have v₂ := (p.joint (m.next e₄) e₅).reverse
    have v₃ := (p.joint m e₁).reverse
    have v₄ := p.joint ((m.next e₁).next e₂) e₃
    simp only [meridian,band,Nat.sub_sub_self (q.le _)] at v₀ v₁ v₂ v₃ v₄
    fin_cases i
    · exact v₀
    · exact v₁
    · exact v₂
    · exact v₃
    exact v₄
  refine ⟨u,fun e => ?_⟩
  obtain ⟨⟨i,(_|_)⟩,rfl⟩ := directed_onto e
  · exact j i
  exact (j i).reverse

theorem Compatible.every_chamber (h : Compatible S f σ) (Q : Packets n) :
    Hodge.Compatible S σ Q := by
  obtain ⟨_,p⟩ := h.lifts 0
  obtain ⟨_,j⟩ := p.interior h.coherent Q
  have s : EdgeSemisimple σ Q := by
    intro k l m e
    exact (j ⟨(k,l,m),e⟩).gap.semi _ (Q.endpoints r e).1 (Q.endpoints r e).2
  refine (Hodge.compatible_iff S σ Q).mpr ⟨s,fun b => ?_⟩
  obtain ⟨_,q⟩ := h.lifts b
  obtain ⟨u,g⟩ := q.interior h.coherent Q
  refine ⟨u,?_⟩
  intro k l m e
  have w := g ⟨(k,l,m),e⟩
  refine ⟨w.start,w.finish,?_⟩
  obtain ⟨p,x,y,t,v⟩ := w.gap
  have eq : p = Q.edge r e := Four.hom_ext
    (x.trans (Q.endpoints r e).1.symm) (y.trans (Q.endpoints r e).2.symm)
  subst p
  exact v.symm

end Association

end CatLib.Frobenius.Growth
