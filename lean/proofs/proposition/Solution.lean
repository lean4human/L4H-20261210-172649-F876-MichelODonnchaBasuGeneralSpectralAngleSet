import Target
import SpectrumToColor

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ E
  ext θ
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := Michel.exists_truncated_period n θ
    exact ⟨hs.1, hs.2.1, q, hq, Michel.spectrum_to_color hq hs⟩
  · rintro ⟨hpos, hpi, q, hq, hc⟩
    exact Michel.color_to_spectrum hpos hpi hq hc
