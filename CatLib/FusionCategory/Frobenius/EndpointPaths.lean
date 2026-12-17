/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedForms

/-! # Checking pullback compatibility at the endpoints of a single edge

A segment and the two stationary endpoint loops determine all the
integrals on a four-point curve. For the converse, finite frame
averaging compares arbitrary loops, including the endpoint inertia.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G H F U W : Type} [Group G] [Group H] [Group F] [Fintype F]
    {A : Rep.{0} ℂ G} {B : Rep.{0} ℂ H} {ω : Integral A W} {η : Integral B U}
    {e : U → W} {ι : F × H →* G}

theorem Pullbacks.compare_path (h : Pullbacks ω e ι η)
    (b : cocycles₁ A) (c : cocycles₁ B)
    (L : A →ₗ[ℂ] B) (lin : ∀ g x, L (A.ρ (ι (1,g)) x) = B.ρ g (L x))
    (aff : ∀ g, L (b (ι (1,g))) = c g) (i j : U) (g : H) :
    L (ω.path (e i) (e j) (ι (1,g)) b) = η.path i j g c := by
  let f := L.comp (average A ι)
  have hf : ∀ t x, f (A.ρ (ι t) x) = B.ρ t.2 (f x) := by
    intro t x
    rw [LinearMap.comp_apply,average_flat,lin,LinearMap.comp_apply]
  have ha (t : F × H) : f (b (ι t)) - c t.2 =
      B.ρ t.2 (L (center A ι b)) - L (center A ι b) := by
    have a := congrArg L (average_affine A ι b t)
    rw [map_sub,map_sub,lin,aff] at a
    exact a
  let d := restrict b ι
  have fixed : average A ι (h.source.path i j (1,g) d) = h.source.path i j (1,g) d := by
    apply average_fixes
    intro k
    have a := h.source.compose i i j (k,1) (1,g) d
    have z := h.source.compose i j j (1,g) (k,1) d
    rw [h.stationary,add_zero] at a
    rw [h.stationary,map_zero,zero_add] at z
    rw [show (k,1) * (1,g) = (1,g) * (k,1) by simp,z] at a
    exact a.symm
  have eq := h.flat f hf d (restrict c (MonoidHom.snd F H)) ⟨_,ha⟩ i j (1,g)
  have src := h.attach b d ⟨0,fun g => by
    change b (ι g) - b (ι g) = _
    rw [sub_self,map_zero,sub_self]⟩ i j (1,g)
  have tgt := h.forget c (restrict c (MonoidHom.snd F H)) ⟨0,fun g => by
    change c g.2 - c g.2 = _
    rw [sub_self,map_zero,sub_self]⟩ i j (1,g)
  change L (average A ι (h.source.path i j (1,g) d)) = _ at eq
  rw [fixed] at eq
  exact (congrArg L src).trans (eq.trans tgt.symm)

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Integral.match_paths (f : Ordered r 4 →* G) (t : Bool → W)
    (ξ : Interval (pull A f)) (b : cocycles₁ A) (c : cocycles₁ (pull A f))
    (h0 : ω.path (t false) (t false) (f (Four.zero r)) b = 0)
    (h1 : ω.path (t true) (t true) (f (Four.one r)) b = 0)
    (seg : ω.segment (t false) (t true) b = ξ.value c)
    (i j : Bool) (g : Ordered r 4) :
    ω.path (t i) (t j) (f g) b = ξ.path i j g c := by
  have all (a k : Bool) : ω.segment (t a) (t k) b = ξ.toIntegral.segment a k c := by
    have aux (l : Bool) : ω.segment (t false) (t l) b = ξ.toIntegral.segment false l c := by
      cases l
      · rw [ω.potential (t false),ξ.toIntegral.potential false,sub_self,sub_self]
      exact seg
    rw [ω.potential (t false),ξ.toIntegral.potential false,aux,aux]
  let E (x : Ordered r 4) := ∀ a k, ω.path (t a) (t k) (f x) b = ξ.path a k x c
  have one : E 1 := fun a k => by rw [map_one]; exact all a k
  have mul (x y) (hx : E x) (hy : E y) : E (x*y) := by
    intro a k
    rw [map_mul,ω.compose _ (t false),ξ.compose _ false,hx,hy]
    rfl
  have step (l : Bool) (x : Ordered r 4)
      (hx : ω.path (t l) (t l) (f x) b = ξ.path l l x c) : E x := by
    intro a k
    have aux := ω.compose (t l) (t l) (t k) (f x) 1 b
    have aux' := ξ.compose l l k x 1 c
    rw [mul_one,hx] at aux
    rw [mul_one] at aux'
    have z := ω.compose (t a) (t l) (t k) 1 (f x) b
    have z' := ξ.compose a l k 1 x c
    rw [one_mul,map_one,Module.End.one_apply,aux] at z
    rw [one_mul,map_one,Module.End.one_apply,aux'] at z'
    rw [z,z']
    change A.ρ (f x) (ω.segment (t l) (t k) b) + _ + ω.segment (t a) (t l) b = _
    rw [all,all]
    rfl
  have inv (x) (hx : E x) : E x⁻¹ := by
    intro a k
    have z := ω.compose (t a) (t a) (t k) (f x) (f x⁻¹) b
    have z' := ξ.compose a a k x x⁻¹ c
    rw [← map_mul,mul_inv_cancel,one,hx] at z
    rw [mul_inv_cancel] at z'
    have eq := add_right_cancel (z.symm.trans z')
    have e := congrArg (A.ρ (f x)⁻¹) eq
    change A.ρ (f x)⁻¹ (A.ρ (f x) _) = A.ρ (f x)⁻¹ (A.ρ (f x) _) at e
    rwa [Representation.inv_self_apply,Representation.inv_self_apply] at e
  have mem : g ∈ Subgroup.closure (insert (Four.zero r) (insert (Four.one r) ∅)) := by
    rw [Four.generate]; trivial
  suffices E g from this i j
  induction mem using Subgroup.closure_induction with
  | one => exact one
  | mul _ _ _ _ h k => exact mul _ _ h k
  | inv _ _ h => exact inv _ h
  | mem x hx =>
    rcases hx with rfl|rfl|h
    · exact step false _ (h0.trans (ξ.start c).symm)
    · exact step true _ (h1.trans (ξ.finish c).symm)
    exact h.elim

private abbrev Frame := Multiplicative (ZMod 1)

private def forgetFrames (η : Integral B U) :
    Integral (pull B (MonoidHom.snd Frame H)) U where
  path i j g := {
    toFun := fun b => η.path i j g.2 (restrict b (MonoidHom.inr Frame H))
    map_add' := fun b c => map_add (η.path i j g.2)
      (restrict b (MonoidHom.inr Frame H)) (restrict c (MonoidHom.inr Frame H))
    map_smul' := fun x b => map_smul (η.path i j g.2) x (restrict b (MonoidHom.inr Frame H)) }
  compose i j k g h b := η.compose i j k g.2 h.2 (restrict b (MonoidHom.inr Frame H))
  represents i b := by
    obtain ⟨z,hz⟩ := η.represents i (restrict b (MonoidHom.inr Frame H))
    refine ⟨z,?_⟩
    rintro ⟨k,g⟩
    rw [Subsingleton.elim k 1]
    exact hz g
  exact_zero b hb i j g := by
    obtain ⟨v,hv⟩ := (H1π_eq_zero_iff b).mp hb
    exact η.exact_zero (restrict b (MonoidHom.inr Frame H))
      ((trivialAlong_iff b (MonoidHom.inr Frame H)).mp ⟨v,fun x => congrFun hv (1,x)⟩) i j g.2

variable {S : FourForms V r} {ρ : Representation ℂ (Ordered r n) V}
    {p : Packets n} {w : Integral (Rep.of ρ) Flag}
    {s x y : Diagonal} {a : Edge s x y}

theorem onEdge_iff : OnEdge S ρ p w a ↔
    ∃ ss : Representation.IsSemisimpleRepresentation (ρ.comp (p.edge r a)),
      ∀ b : cocycles₁ (Rep.of ρ),
        w.path {s,x} {s,x} (p.loopAt r x) b = 0 ∧
        w.path {s,y} {s,y} (p.loopAt r y) b = 0 ∧
        w.segment {s,x} {s,y} b = (S.form _ ss).value (restrict b (p.edge r a)) := by
  constructor
  · rintro ⟨ss,F,grp,fin,ι,he,⟨h⟩⟩
    refine ⟨ss,fun b => ?_⟩
    have eq := h.compare_path b (restrict b (p.edge r a)) LinearMap.id
      (fun g v => by rw [he]; rfl) (fun g => by rw [he]; rfl)
    simp only [he,LinearMap.id_apply] at eq
    rw [← (p.endpoints r a).1,← (p.endpoints r a).2]
    refine ⟨(eq false false _).trans ((S.form _ ss).start _),
      (eq true true _).trans ((S.form _ ss).finish _),?_⟩
    have e1 := eq false true 1
    rw [map_one] at e1
    exact e1
  rintro ⟨ss,h⟩
  let f := p.edge r a
  let π := MonoidHom.snd Frame (Ordered r 4)
  let u := MonoidHom.inr Frame (Ordered r 4)
  let ξ := S.form _ ss
  let ψ := forgetFrames ξ.toIntegral
  refine ⟨ss,Frame,inferInstance,inferInstance,f.comp π,fun _ => rfl,
    ⟨⟨ψ,ψ,?_,?_,?_,?_⟩⟩⟩
  · rintro b c ⟨z,hz⟩ i j g
    obtain ⟨hx,hy,seg⟩ := h b
    rw [← (p.endpoints r a).1] at hx
    rw [← (p.endpoints r a).2] at hy
    have eq := Integral.match_paths (ω := w) f (ends s x y) ξ b (restrict b f)
      hx hy seg i j g.2
    exact eq.trans (S.flat _ _ ss ss LinearMap.id (fun _ _ => rfl) (restrict b f)
      (restrict c u) ⟨z,fun t => hz (1,t)⟩ i j g.2)
  · rintro b c ⟨z,hz⟩ i j g
    exact S.flat _ _ ss ss LinearMap.id (fun _ _ => rfl) b
      (restrict c u) ⟨z,fun t => hz (1,t)⟩ i j g.2
  · rintro L hL b c ⟨z,hz⟩ i j g
    exact S.flat _ _ ss ss L (fun t => hL (1,t)) (restrict b u)
      (restrict c u) ⟨z,fun t => hz (1,t)⟩ i j g.2
  · intro i k b
    change ξ.toIntegral.segment i i (restrict b u) = 0
    rw [ξ.toIntegral.potential i,sub_self]

end CatLib.Frobenius.Hodge
