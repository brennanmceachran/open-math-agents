import OMAStatements.S_mo_386702

-- Problem: 'The' object of composable triples in an internal category
-- Upstream: formal-conjectures statements/mo-386702.lean:0 (declaration OMA.S_mo_386702.main)
-- Credit: @brennanmceachran (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_386702

theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C instC instPB O A dom cod m hd hc
  dsimp only
  let α := pullbackAssoc cod dom cod dom
  have compare (W : C) (f g h : W ⟶ A)
      (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom) :
      tripleL dom cod f g h hfg hgh ≫ α.hom = tripleR dom cod f g h hfg hgh := by
    apply pullback.hom_ext
    · simp [α, tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · apply pullback.hom_ext <;> simp [α, tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  refine ⟨compare, α.inv_comp_eq.symm, ?_⟩
  constructor
  · intro heq W f g h hfg hgh
    rw [heq, ← Category.assoc, compare]
  · intro hall
    let f := l12 dom cod ≫ pullback.fst cod dom
    let g := l12 dom cod ≫ pullback.snd cod dom
    let h := l3 dom cod
    have hfg : f ≫ cod = g ≫ dom := by
      simp only [f, g, Category.assoc, pullback.condition]
    have hgh : g ≫ cod = h ≫ dom := by
      simpa only [g, h, l12, l3, Category.assoc] using
        (pullback.condition (f := pullback.snd cod dom ≫ cod) (g := dom))
    have hid : tripleL dom cod f g h hfg hgh = 𝟙 _ := by
      apply pullback.hom_ext
      · apply pullback.hom_ext <;> simp [tripleL, f, g, l12, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp [tripleL, h, l3, pullback.lift_snd]
    have htest := hall _ f g h hfg hgh
    rw [← compare, hid] at htest
    simpa using htest
