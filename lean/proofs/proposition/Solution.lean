import Target
import PackingSevenBridge

theorem wishpool_solution : wishpool_target_prop := by
  change _ ∧ _
  refine ⟨⟨PackingSeven.f, PackingSeven.c, ?_, PackingSeven.equality_separated,
    PackingSeven.dominates⟩, ?_⟩
  · intro x
    exact PackingSeven.radius_bounds (PackingSeven.residue x)
  · rintro t ⟨g, part, bounds, sep, dom⟩
    by_contra h
    have h5 : t ≤ 5 := by omega
    exact PackingSeven.excludes_five PackingSeven.finiteObstruction g part
      (fun x => ⟨(bounds x).1, (bounds x).2.trans h5⟩) sep dom
