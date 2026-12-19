import Target
import GeneralStrict

open GI

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn p hp hp' x y hx hy hm
  rcases eq_or_lt_of_le hn with hn2|hn3
  · subst n
    exact dimension_two p hp hp' x y hx hy hm
  · have hstrict (hne : x≠y) := general_curvature_strict p x y (by omega) hp hp' hx hy hm hne
    refine ⟨?_,hstrict⟩
    by_cases he : x=y
    · rw [he]
    · exact (hstrict he).le
