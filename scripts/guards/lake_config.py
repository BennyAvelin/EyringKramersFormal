"""Read the simple TOML library tables without third-party Python packages.

Python 3.11+ uses tomllib. On Python 3.10 the accepted subset is deliberately
small: ordinary [[lean_lib]] tables, basic string keys/values, one-line JSON-style
arrays. Unsupported library/config table syntax fails closed; it is never ignored.
"""
import json
import re

REGISTRY_LIBRARIES = {
    'EyringKramer': {'name': 'EyringKramer', 'globs': ['EyringKramer', 'EyringKramer.+']},
    'RegistryChallenges': {
        'name': 'RegistryChallenges',
        'roots': ['RegistryEntries.Challenge'],
        'globs': ['RegistryEntries.Challenge.+'],
    },
    'RegistrySolutions': {
        'name': 'RegistrySolutions',
        'roots': ['RegistryEntries.Solution'],
        'globs': ['RegistryEntries.Solution.+'],
    },
}


def check_registry_libraries(text):
    libraries = loads(text).get('lean_lib', [])
    by_name = {library.get('name'): library for library in libraries}
    if len(libraries) != len(by_name) or by_name != REGISTRY_LIBRARIES:
        raise ValueError('lakefile.toml: expected the reviewed registry lean_lib tables')


def loads(text):
    try:
        import tomllib
    except ImportError:
        return subset(text)
    return tomllib.loads(text)


def subset(text):
    libraries, current, options, option_table = [], None, {}, False
    for number, line in enumerate(text.splitlines(), 1):
        # Strip comments outside quoted basic strings (TOML's common Lake profile).
        quoted, escaped, clean = False, False, []
        for char in line:
            if char == '#' and not quoted:
                break
            clean.append(char)
            if char == '"' and not escaped:
                quoted = not quoted
            escaped = char == '\\' and not escaped
        code = ''.join(clean).strip()
        if not code:
            continue
        if code.startswith('['):
            header = re.sub(r'\s+', '', code)
            if header not in {'[[lean_lib]]', '[[require]]', '[leanOptions]'}:
                raise ValueError(f'lakefile.toml:{number}: unsupported table header {code!r}')
            current = None
            option_table = header == '[leanOptions]'
            if header == '[[lean_lib]]':
                current = {}
                libraries.append(current)
            continue
        if current is None:
            if option_table:
                match = re.fullmatch(r'([A-Za-z_][A-Za-z0-9_.]*)\s*=\s*(.+)', code)
                if match is None or match[1] in options:
                    raise ValueError(f'lakefile.toml:{number}: unsupported/duplicate Lean option')
                options[match[1]] = json.loads(match[2])
                continue
            if re.match(r'[\"\']?lean_lib\b', code):
                raise ValueError('inline/alternate lean_lib syntax requires TOML reader review')
            continue
        match = re.fullmatch(r'(name|roots|globs|srcDir)\s*=\s*(.+)', code)
        if match is None or match[1] in current:
            raise ValueError(f'lakefile.toml:{number}: unsupported/duplicate library setting')
        current[match[1]] = json.loads(match[2])
    return {'lean_lib': libraries, 'leanOptions': options}
