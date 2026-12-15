"""Check that each reference source is looked for where it is fetched to."""

import hashlib
import tempfile
import unittest
from pathlib import Path

import fetch_sources


class References(unittest.TestCase):
    def test_each_reference_is_checked_at_its_own_path(self):
        with tempfile.TemporaryDirectory() as directory:
            sources = Path(directory)
            contents = {'musl/memcmp.c': b'int memcmp;', 'other/strlen.c': b'int strlen;'}
            for name, data in contents.items():
                path = fetch_sources.reference_path(sources, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            expected = {name: hashlib.sha256(data).hexdigest() for name, data in contents.items()}
            fetch_sources.check_references(sources, expected)
            for name in contents:
                with self.assertRaises(SystemExit):
                    fetch_sources.check_references(sources, {name: hashlib.sha256(b'').hexdigest()})
            fetch_sources.reference_path(sources, 'other/strlen.c').unlink()
            with self.assertRaises(SystemExit):
                fetch_sources.check_references(sources, expected)


if __name__ == '__main__':
    unittest.main()
