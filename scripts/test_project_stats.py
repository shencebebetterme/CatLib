"""Regression tests for the published reader and core statistics."""

import unittest

if __package__:
    from .project_stats import reader_count, refresh_readme
else:
    from project_stats import reader_count, refresh_readme


class ProjectStatsTest(unittest.TestCase):
    def test_public_readers(self):
        source = """public import papers.P1.Main
public import papers.P1.Main
public import papers.P1.Proof
public import results.A -- comment
import results.B
/- public import results.C
public import papers.P2.Main
-/
"""
        self.assertEqual(reader_count(source, "papers"), 1)
        self.assertEqual(reader_count(source, "results"), 1)

    def test_refresh_is_idempotent(self):
        text = ("**8 subjects** and **20 indexed papers**\n"
                "<!-- core-stats -->\nold table\n<!-- /core-stats -->\nFooter\n")
        updated = refresh_readme(text, "new table", 55, 175)
        self.assertEqual(updated, text.replace("8 subjects", "55 subjects")
                         .replace("20 indexed papers", "175 indexed papers")
                         .replace("old table", "new table"))
        self.assertEqual(refresh_readme(updated, "new table", 55, 175), updated)
        with self.assertRaises(ValueError):
            refresh_readme(text.replace("8 subjects", "eight topics"), "new table", 55, 175)
