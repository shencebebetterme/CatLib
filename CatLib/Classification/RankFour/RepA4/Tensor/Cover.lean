/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:32:12 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Lines
public import CatLib.Classification.RankFour.RepA4.Tensor.Comparison
public import CatLib.Classification.RankFour.RepA4.Tensor.Marked

/-! # Exhaustiveness of the two tensor models

De-equivariantization, pointed reconstruction and correction of the
lineators combine to realize any category with this fusion rule.
No positivity, pivotal or braiding data are part of the input.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace Triality
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem cover {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table) :
    ∃ i : ZMod 2, IsTensorEquivalent ℂ C (Model i) := by
  obtain ⟨D,d,f,a,t,E,m,add,lin,ker⟩ := tensor_descent h
  obtain ⟨x,hx,move⟩ := line_labels h E ker
  obtain ⟨i,F,fm,fa,fl,fe,l⟩ := marked move hx
  have u (g : Three) (b : Klein) :
      Nonempty ((act D g).obj (F.obj (line i b)) ≅ F.obj (line i (rotate g b))) :=
    ⟨(act D g).mapIso (l b).some ≪≫ (move g b).some ≪≫ (l (rotate g b)).some.symm⟩
  have q := triality_equivalence (lines i) (act_line i) F u
  have s : IsTensorEquivalent ℂ C (EquivariantObject Three D) :=
    (isTensorEquivalent_iff ℂ _ _).mpr ⟨E,m,add,lin⟩
  exact ⟨i,s.trans q.symm⟩

end Triality
end CatLib.RankFour.RepA4
