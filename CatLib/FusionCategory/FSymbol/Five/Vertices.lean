/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:03:20 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Vertex
public import CatLib.FusionCategory.FSymbol.Reindex
public import CatLib.FusionCategory.FSymbol.Transport
public import CatLib.FusionCategory.FSymbol.Conjugate
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-!
# Trivalent bases for numbered multiplicity-free rank-five categories

A choice of generating vertices gives a solution of the sparse pentagon
system. Tensor equivalence acts by a permutation preserving the rule and
a gauge. Matching up to unital gauges gives an equivalence preserving
every label. Scalar conjugation acts entrywise.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Five
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {X Y : Type*} [Category* X] [FusionCategory ℂ X]
    [Category* Y] [FusionCategory ℂ Y]
    (t : FusionTable 5) (e : Label ≃ SimpleClass X)

structure Vertices where
  model : Realization ℂ X (allows t)
  unit : 𝟙_ X ≅ model.X 0
  unital : model.IsUnital 0 unit
  generates : model.Generates
  objects : model.X = fun i => (e i).rep

namespace Vertices
variable {t e} {f : Label ≃ SimpleClass Y}

theorem exists_of_table {d : Label → Label} (law : t.Laws 0 d)
    (free : ∀ a b c, t a b c ≤ 1) (he : categoryTable ℂ e = t) :
    Nonempty (Vertices t e) := by
  have mult (a b c : Label) :
      fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = if allows t a b c then 1 else 0 := by
    change categoryTable ℂ e a b c = _
    rw [he]
    unfold allows
    split <;> specialize free a b c <;> omega
  have l (a b : Label) : allows t 0 a b ↔ a = b := by
    simp [allows,law.1]
  have r (a b : Label) : allows t a 0 b ↔ a = b := by
    simp [allows,law.2.1]
  obtain ⟨Q,u,v,w,p⟩ := Realization.of_numbering e 0 (law.simple_labels ℂ e he).1 l r mult
  exact ⟨Q,u,v,w,p⟩

variable (P : Vertices t e) (Q : Vertices t f)

def solution : Solution t where
  F := P.model.fSymbol
  supported := P.model.fSymbol_supported
  pentagon := P.model.fSymbol_pentagon
  normal := P.model.fSymbol_normalized P.unital
  inverse := ⟨_,P.model.fSymbol_isInverse⟩
  left_rule := P.unital.fusion_left
  right_rule := P.unital.fusion_right

theorem marked_equivalence (h : ∃ g j : Gauge, UnitalGauge 0 g ∧ UnitalGauge 0 j ∧
    gauge g P.solution.F = gauge j Q.solution.F) :
    ∃ E : X ≌ Y, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨g,j,u,v,a⟩ := h
  have b : (P.model.rescale g).fSymbol = (Q.model.rescale j).fSymbol := by
    rw [Realization.rescale_fSymbol,Realization.rescale_fSymbol]
    exact a
  obtain ⟨E,l,m,w⟩ := (P.model.rescale g).tensor_equivalence (Q.model.rescale j) b
    (P.unital.rescale _ u) (Q.unital.rescale _ v) (P.generates.rescale g) (Q.generates.rescale j)
  change ∀ i, Nonempty (E.functor.obj (P.model.X i) ≅ Q.model.X i) at w
  rw [P.objects,Q.objects] at w
  exact ⟨E,l,m,w⟩

theorem of_equivalence (E : X ≌ Y) [E.functor.Additive] [E.functor.Linear ℂ]
    [E.functor.Monoidal] :
    ∃ (p : Equiv.Perm Label) (g : Gauge),
      (∀ a b c, allows t a b c ↔ allows t (p a) (p b) (p c)) ∧
      P.solution.F = gauge g (fun a b c d x y =>
        Q.solution.F (p a) (p b) (p c) (p d) (p x) (p y)) := by
  obtain ⟨p,u,m⟩ := P.model.label_change Q.model P.generates Q.generates E
  have same (a b c : Label) : allows t a b c ↔ allows t (p a) (p b) (p c) := by
    specialize m a b c
    rw [P.model.multiplicity,Q.model.multiplicity] at m
    split_ifs at m <;> tauto
  obtain ⟨g,h⟩ := P.model.exists_gauge (Q.model.reindex p same) E.functor (fun i => (u i).some)
  exact ⟨p,g,same,h⟩

def conjugate (σ : ℂ ≃+* ℂ) :
    letI := FusionCategory.conjugate (C:=X) σ
    Vertices t e := by
  let R := P.model.conjugate σ
  let u := P.unit
  have a := P.unital.conjugate σ
  have b := P.generates.conjugate σ
  have w := P.objects
  letI := FusionCategory.conjugate (C:=X) σ
  exact ⟨R,u,a,b,w⟩

theorem conjugate_solution (σ : ℂ ≃+* ℂ) (a b c d x y : Label) :
    let v := P.solution.F a b c d x y
    let R := P.conjugate σ
    letI := FusionCategory.conjugate (C:=X) σ
    R.solution.F a b c d x y = σ v := rfl

end Vertices
end FSymbol.Five
